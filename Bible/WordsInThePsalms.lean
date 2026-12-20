import Bible.Catalog
import VerifiedTalmud.AngelsFromTheRiver
import VerifiedTalmud.AsaAndTheConscripts
import VerifiedTalmud.JerusalemWatchmenAnswers
import VerifiedTalmud.MichaelOffersInZevul
import VerifiedTalmud.NationsConcededTheFirstWords
import VerifiedTalmud.SongAsServiceInTheName
import VerifiedTalmud.TwoKillersAtOneInn
import VerifiedTalmud.WhatCeasedWithTheSanhedrinAndTheTemple
import VerifiedTalmud.WordsLearnedFromTheMaidservant

namespace Bible.WordsInThePsalms

open Talmud

/-! Psa.32.6 Lam.3.23 |  | Does one company each morning give the same count as one angel per utterance?
Chagigah 14a sets the daily creation from the river of fire beside creation by utterance in the psalm. In the first model the number of companies equals the number of days. In the second the number of angels equals the number of utterances. Equality of the two numerical counts therefore requires equal inputs. This compares counts without equating a company to an angel. -/
theorem angels (companies days angels utterances : Nat)
    (daily : companies = days * 1)
    (spoken : angels = utterances) : companies = angels ↔ days = utterances := by
  rw [(AngelsFromTheRiver.textualCase companies days).2 daily,spoken]

/-! Psa.24.14 |  | Which third explanation is added to experience and a teacher’s report?
Sotah 10a uses the psalm’s promise to those who fear God as a third explanation for the reported knowledge. Counting one slot for experience and one for a teacher, the total reaches three precisely when the appeal to the verse contributes one. The count leaves the alternatives open. -/
theorem covenant (experience teacher verse : Nat)
    (a : experience = 1)
    (b : teacher = 1) : experience + teacher + verse = 3 ↔ verse = 1 := by
  exact ⟨fun h => by omega,(AsaAndTheConscripts.textualCase experience teacher verse).2 a b⟩

/-! Psa.131.13 Psa.101.14 Psa.146.2 Isa.62.6 Isa.62.7 | jerusalem | Where does the answer about earlier times occur in the watchmen’s discussion?
Menachot 87a gives the petition for mercy on Sion before the rebuilding of Jerusalem. The answer for the earlier period comes after both in the discussion. The three offsets are therefore ordered by their positions in the text, independently of the periods they describe. -/
theorem watch (answers : Catalog.Entry → List Nat)
    (responses : answers Catalog.jerusalem = [JerusalemWatchmenAnswers.mercy,JerusalemWatchmenAnswers.rebuilding,JerusalemWatchmenAnswers.earlier])
    (i : Nat) :
    (i ∈ answers Catalog.jerusalem ∧ JerusalemWatchmenAnswers.rebuilding < i) ↔ i = JerusalemWatchmenAnswers.earlier := by
  have h := JerusalemWatchmenAnswers.textualCase.2
  have k := JerusalemWatchmenAnswers.consequence.2.2
  rw [responses]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

/-! Psa.41.9 |  | Under which conditions does the night song distinguish the night from the day?
Chagigah 12b reads the canticle at night as the song of the angels of Maon, silent by day. Comparing the night setting with its opposite, exactly one has song if and only if this angelic choir is selected. -/
theorem song (night choir : Bool) :
    MichaelOffersInZevul.sings night choir ≠ MichaelOffersInZevul.sings (!night) choir ↔ choir = true := by
  have a := (MichaelOffersInZevul.consequence night).2
  have b := (MichaelOffersInZevul.consequence (!night)).2
  cases choir
  · rw [a.2,b.2]
    decide
  · rw [a.1,b.1]
    cases night <;> decide

/-! Psa.137.4 Exo.20.2 Exo.20.3 Exo.20.12 |  | What changes the kings’ judgment about the first words?
Kiddushin 31a relates the plural “words” to the command to honour parents. The model accepts the first words exactly when the command about parents is included and the exclusive self-honour reading is abandoned. -/
theorem kings (selfOnly parents : Bool) :
    NationsConcededTheFirstWords.nationsConcede selfOnly parents = true ↔
    parents = true ∧ selfOnly = false := by
  cases selfOnly
  · cases parents
    · rw [(NationsConcededTheFirstWords.consequence false).2.2]
      decide
    · rw [(NationsConcededTheFirstWords.consequence false).2.1]
      decide
  · rw [(NationsConcededTheFirstWords.textualCase parents).2.1]
    simp

/-! Psa.18.9 Deu.28.47 |  | Is rejoicing the heart alone enough for the proposed identification of service with song?
Arakhin 11a objects that the precepts too rejoice the heart. Its answer requires the second expression about goodness of heart. Holding joy fixed, the model’s reading of service with joy and a good heart turns exactly on that additional condition. -/
theorem joy (goodHeart : Bool) :
    SongAsServiceInTheName.joyfulService true goodHeart = true ↔ goodHeart = true := by
  rw [(SongAsServiceInTheName.consequence true goodHeart).2]
  simp

/-! Psa.24.8 |  | Does guidance on the way distinguish the righteous from sinners in this reading?
Makkot 10b begins with the psalm about guiding sinners, then argues all the more for the righteous. For a list of travellers, guidance for every member is equivalent in the imported model to each member falling under at least one of the two descriptions. -/
theorem way (travellers : List (Bool × Bool)) :
    (∀ p ∈ travellers, TwoKillersAtOneInn.guided p.1 p.2 = true) ↔
    (∀ p ∈ travellers, p.1 = true ∨ p.2 = true) := by
  constructor
  · intro h p hp
    simpa [TwoKillersAtOneInn.guided] using h p hp
  · intro h p hp
    rcases h p hp with a | b
    · rw [a]
      exact (TwoKillersAtOneInn.textualCase p.1 p.2).2.1
    · rw [b]
      exact (TwoKillersAtOneInn.textualCase p.1 p.2).2.2

/-! Psa.11.2 Isa.24.9 |  | Which of the three losses includes people of faith in the list?
Sotah 48a cites the cry about the disappearance of the faithful in the group attached to the destruction of the Temple. Restricting the event code to the three documented cases singles out the third. The first group concerns song and the second concerns Urim and Thummim. -/
theorem faithful (event : Nat)
    (bound : event < 3) :
    "אנשי אמנה" ∈ WhatCeasedWithTheSanhedrinAndTheTemple.ceasedWith event ↔ event = 2 := by
  have h : event = 0 ∨ event = 1 ∨ event = 2 := by omega
  rcases h with rfl | rfl | rfl
  · rw [WhatCeasedWithTheSanhedrinAndTheTemple.textualCase.2]
    decide
  · rw [WhatCeasedWithTheSanhedrinAndTheTemple.consequence.2.1]
    decide
  · decide

/-! Psa.54.23 Isa.14.23 |  | Which word in the four examples is explained by a traveller?
Rosh Hashanah 26b reports three terms clarified by the maidservant and the psalm’s word for a burden by an Arab traveller. The latter account concerns a load carried on a journey. Only the fourth term has a different source from the word for the broom in Isaias. -/
theorem burden (word : Nat)
    (bound : word < 4) :
    WordsLearnedFromTheMaidservant.source word ≠ WordsLearnedFromTheMaidservant.source 2 ↔ word = 3 := by
  obtain ⟨a,b,c⟩ := WordsLearnedFromTheMaidservant.textualCase.2
  have h : word = 0 ∨ word = 1 ∨ word = 2 ∨ word = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · rw [a,c]
    decide
  · rw [b,c]
    decide
  · rw [c]
    decide
  · rw [WordsLearnedFromTheMaidservant.consequence.2,c]
    decide

end Bible.WordsInThePsalms

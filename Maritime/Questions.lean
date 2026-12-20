import Maritime.Index

/-! The selected question for each episode in the order of Canon.episodes.
The four numbers are chapter, opening verse, closing verse and the
specific verse supporting the question. Lean resolves every proof name. -/
namespace Bible.Maritime
open Canon Register

def questions : List Selection := [
  ⟨⟨.«Gen», 8, 6⟩, 12, 11, ``Bible.ShipAccounts.leaf⟩,
  ⟨⟨.«Exo», 2, 1⟩, 10, 5, ``Bible.ShipNames.basket⟩,
  ⟨⟨.«Jon», 1, 3⟩, 16, 13, ``Bible.Voyages.sailors⟩,
  ⟨⟨.«Jon», 2, 1⟩, 11, 3, ``Bible.WordsOverWater.downAndUp⟩,
  ⟨⟨.«Jos», 4, 1⟩, 9, 8, ``Bible.JordanEpisodes.stones⟩,
  ⟨⟨.«Luk», 5, 1⟩, 11, 7, ``Bible.Voyages.partners⟩,
  ⟨⟨.«Jhn», 21, 1⟩, 14, 11, ``Bible.Voyages.net⟩,
  ⟨⟨.«Act», 27, 27⟩, 32, 29, ``Bible.ActsVessels.stern⟩,
  ⟨⟨.«Act», 27, 33⟩, 38, 35, ``Bible.ActsVessels.bread⟩,
  ⟨⟨.«Act», 27, 39⟩, 44, 44, ``Bible.Voyages.ashore⟩,
  ⟨⟨.«Act», 28, 1⟩, 10, 2, ``Bible.ActsMalta.islanders⟩,
  ⟨⟨.«Tob», 6, 1⟩, 9, 5, ``Bible.TobiasJourney.kept⟩,
  ⟨⟨.«Wis», 14, 1⟩, 7, 1, ``Bible.Waters.plank⟩,
  ⟨⟨.«Exo», 15, 19⟩, 21, 20, ``Bible.SeaCrossings.timbrel⟩,
  ⟨⟨.«Jos», 3, 11⟩, 17, 16, ``Bible.JordanEpisodes.waters⟩,
  ⟨⟨.«2Ki», 5, 9⟩, 14, 14, ``Bible.JordanEpisodes.naaman⟩,
  ⟨⟨.«2Ki», 6, 1⟩, 7, 6, ``Bible.Waters.recovered⟩,
  ⟨⟨.«Ezk», 27, 3⟩, 9, 5, ``Bible.ShipNames.shipyard⟩,
  ⟨⟨.«Psa», 106, 23⟩, 32, 30, ``Bible.Waters.haven⟩,
  ⟨⟨.«Mrk», 4, 35⟩, 40, 38, ``Bible.MarkSower.stern⟩,
  ⟨⟨.«Mat», 14, 22⟩, 33, 31, ``Bible.ShipNames.rescue⟩,
  ⟨⟨.«Act», 8, 26⟩, 39, 36, ``Bible.SeaJourneys.traveller⟩,
  ⟨⟨.«Act», 16, 11⟩, 15, 13, ``Bible.ActsPhilippi.riverside⟩,
  ⟨⟨.«Act», 21, 1⟩, 7, 7, ``Bible.SeaJourneys.ports⟩,
  ⟨⟨.«Jhn», 4, 5⟩, 15, 11, ``Bible.SeaJourneys.draw⟩,
  ⟨⟨.«Ezk», 47, 1⟩, 12, 5, ``Bible.Waters.depth⟩,
  ⟨⟨.«Gen», 21, 14⟩, 21, 19, ``Bible.Waters.refill⟩,
  ⟨⟨.«1Ki», 9, 26⟩, 28, 26, ``Bible.ShipNames.goldSource⟩,
  ⟨⟨.«1Ki», 22, 49⟩, 50, 49, ``Bible.Waters.damaged_fleet⟩,
  ⟨⟨.«2Ma», 12, 3⟩, 9, 9, ``Bible.ShipNames.fire⟩,
  ⟨⟨.«Rev», 22, 1⟩, 5, 2, ``Bible.SeaJourneys.fruit⟩,
  ⟨⟨.«Jas», 3, 3⟩, 6, 4, ``Bible.WaterWitnesses.rudder⟩,
  ⟨⟨.«Gen», 6, 13⟩, 22, 15, ``Bible.Voyages.ark_decks⟩,
  ⟨⟨.«Gen», 7, 11⟩, 17, 17, ``Bible.ArkAndShore.rain⟩,
  ⟨⟨.«Gen», 9, 8⟩, 17, 13, ``Bible.Waters.local_flood⟩,
  ⟨⟨.«Gen», 24, 15⟩, 21, 20, ``Bible.GenesisWells.drawing⟩,
  ⟨⟨.«Gen», 26, 18⟩, 22, 22, ``Bible.GenesisWells.room⟩,
  ⟨⟨.«Gen», 32, 22⟩, 30, 22, ``Bible.Waters.ford⟩,
  ⟨⟨.«Exo», 14, 19⟩, 25, 20, ``Bible.SeaCrossings.barrier⟩,
  ⟨⟨.«Exo», 15, 22⟩, 27, 27, ``Bible.Waters.elim⟩,
  ⟨⟨.«Num», 20, 7⟩, 13, 11, ``Bible.EpisodeWells.meribah⟩,
  ⟨⟨.«1Ki», 17, 2⟩, 7, 7, ``Bible.JordanEpisodes.carith⟩,
  ⟨⟨.«2Ki», 2, 7⟩, 14, 14, ``Bible.JordanEpisodes.mantle⟩,
  ⟨⟨.«Isa», 43, 1⟩, 4, 2, ``Bible.Waters.passage⟩,
  ⟨⟨.«Isa», 55, 1⟩, 3, 1, ``Bible.Waters.free_water⟩,
  ⟨⟨.«Jdt», 12, 5⟩, 9, 6, ``Bible.Waters.leave_window⟩,
  ⟨⟨.«Mat», 3, 13⟩, 17, 15, ``Bible.SeaJourneys.permission⟩,
  ⟨⟨.«Mrk», 1, 16⟩, 20, 20, ``Bible.SeaJourneys.hired_hands⟩,
  ⟨⟨.«Mrk», 6, 45⟩, 52, 48, ``Bible.SeaJourneys.recognition⟩,
  ⟨⟨.«Jhn», 2, 6⟩, 11, 6, ``Bible.SeaJourneys.jars⟩,
  ⟨⟨.«Jhn», 9, 6⟩, 11, 7, ``Bible.SeaJourneys.sent⟩,
  ⟨⟨.«Act», 20, 13⟩, 16, 14, ``Bible.ShipNames.rendezvous⟩,
  ⟨⟨.«Act», 28, 11⟩, 15, 11, ``Bible.ActsMalta.castors⟩,
  ⟨⟨.«Heb», 6, 17⟩, 20, 19, ``Bible.EpisodeWitnesses.anchor⟩,
  ⟨⟨.«1Ma», 13, 27⟩, 30, 29, ``Bible.ShipNames.carvings⟩,
  ⟨⟨.«Dan», 3, 77⟩, 80, 79, ``Bible.SongOfThree.waters⟩,
  ⟨⟨.«Jhn», 6, 16⟩, 21, 19, ``Bible.JohnCrossing.oars⟩,
  ⟨⟨.«Act», 27, 13⟩, 18, 16, ``Bible.VoyageToRome.hazard⟩,
  ⟨⟨.«Luk», 8, 22⟩, 25, 25, ``Bible.LukeStorm.calm⟩,
  ⟨⟨.«Jhn», 6, 22⟩, 25, 23, ``Bible.ShipNames.otherBoats⟩,
  ⟨⟨.«Act», 27, 1⟩, 5, 3, ``Bible.VoyageToRome.custody⟩,
  ⟨⟨.«Mrk», 4, 1⟩, 2, 1, ``Bible.MarkSower.aboard⟩,
  ⟨⟨.«Gen», 8, 1⟩, 5, 4, ``Bible.ShipNames.rest⟩,
  ⟨⟨.«Act», 27, 19⟩, 25, 22, ``Bible.ActsVessels.persons⟩,
  ⟨⟨.«Exo», 14, 10⟩, 14, 13, ``Bible.SeaCrossings.complaint⟩,
  ⟨⟨.«Mrk», 3, 7⟩, 10, 9, ``Bible.Galilee.precaution⟩,
  ⟨⟨.«Mrk», 6, 32⟩, 34, 33, ``Bible.MarkWatch.foot⟩,
  ⟨⟨.«Mrk», 6, 53⟩, 56, 53, ``Bible.MarkWatch.shore⟩,
  ⟨⟨.«Mat», 15, 37⟩, 39, 37, ``Bible.MatthewSea.threeDays⟩,
  ⟨⟨.«Luk», 8, 36⟩, 39, 39, ``Bible.LukeStorm.returnVoyage⟩,
  ⟨⟨.«Act», 27, 6⟩, 8, 8, ``Bible.VoyageToRome.approach⟩,
  ⟨⟨.«Num», 24, 23⟩, 24, 24, ``Bible.ShipNames.galleys⟩,
  ⟨⟨.«Exo», 7, 19⟩, 21, 21, ``Bible.EpisodeWells.river⟩,
  ⟨⟨.«Gen», 1, 6⟩, 10, 9, ``Bible.GenesisWells.shore⟩,
  ⟨⟨.«Jdg», 7, 4⟩, 7, 6, ``Bible.EpisodeWitnesses.lapping⟩,
  ⟨⟨.«2Sa», 23, 15⟩, 17, 16, ``Bible.TwoSamuelMighty.pouredOut⟩,
  ⟨⟨.«1Ki», 18, 42⟩, 45, 44, ``Bible.KingsWaters.lookout⟩,
  ⟨⟨.«2Ch», 32, 2⟩, 4, 4, ``Bible.EpisodeWitnesses.springHeads⟩,
  ⟨⟨.«2Ch», 20, 35⟩, 37, 37, ``Bible.Fleets.venture⟩,
  ⟨⟨.«2Co», 11, 25⟩, 27, 25, ``Bible.SeaPassages.wrecks⟩,
  ⟨⟨.«Act», 27, 9⟩, 12, 11, ``Bible.ActsVessels.officers⟩,
  ⟨⟨.«Act», 27, 26⟩, 28, 28, ``Bible.VoyageToRome.soundings⟩,
  ⟨⟨.«Sng», 8, 6⟩, 7, 7, ``Bible.Wisdom.waters⟩,
  ⟨⟨.«Heb», 11, 29⟩, 29, 29, ``Bible.HebrewsWitnesses.crossing⟩,
  ⟨⟨.«Heb», 11, 7⟩, 7, 7, ``Bible.ArkAndShore.obedience⟩,
  ⟨⟨.«Rev», 1, 9⟩, 11, 9, ``Bible.ApocalypseOpening.island⟩,
  ⟨⟨.«Rev», 8, 8⟩, 11, 9, ``Bible.Patmos.thirds⟩,
  ⟨⟨.«Rev», 10, 1⟩, 6, 2, ``Bible.ApocalypseReadings.feet⟩,
  ⟨⟨.«Rev», 12, 14⟩, 16, 16, ``Bible.ApocalypseDragon.waters⟩,
  ⟨⟨.«Rev», 18, 17⟩, 21, 19, ``Bible.SeaPassages.merchants⟩]

set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

theorem exact_passages : questions.map Selection.refs = episodes := by decide +kernel

theorem distinct_openings : (questions.map Selection.anchor).Nodup := by decide +kernel

theorem distinct_models : (questions.map Selection.model).Nodup := by decide +kernel

theorem checked : questions.all Selection.supports = true := by decide +kernel

theorem question_iff (passage : List Ref) :
    passage ∈ episodes ↔ ∃ e ∈ questions, e.refs = passage := by
  rw [← exact_passages,List.mem_map]

theorem question_at {e : Selection} (h : e ∈ questions) :
    e.refs ∈ episodes ∧ e.refs.head? = some e.anchor ∧ e.focus ∈ e.refs ∧
      ∃ item ∈ arguments e.focus, item.name = e.model ∧ item.claim :=
  ⟨(question_iff ..).mpr ⟨e,h,rfl⟩,
    (e.supports_iff).mp (List.all_eq_true.mp checked e h)⟩

theorem for_each_title (episode : Concordance.Episode) (h : episode ∈ Concordance.stories) :
    ∃ e ∈ questions, e.refs = episode.refs ∧ e.focus ∈ episode.refs ∧
      ∃ item ∈ arguments e.focus, item.name = e.model ∧ item.claim := by
  have mem : episode.refs ∈ episodes := by
    rw [← Concordance.passages]
    exact List.mem_map_of_mem h
  obtain ⟨e,existsHere,same⟩ := (question_iff ..).mp mem
  obtain ⟨_,_,inside,proof⟩ := question_at existsHere
  exact ⟨e,existsHere,same,same ▸ inside,proof⟩

end Bible.Maritime

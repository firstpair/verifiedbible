import Editions.Library
import Canon.Lexical

/-! The inherited references beyond capitalized God and Lord have explicit
Hebrew, Aramaic or Greek words at the parallel address. An occurrence by
itself does not settle the reference of the title. -/
namespace Bible.Editions
open Canon

def hasTitle (t : TitleSource) (lang : Language) : Bool :=
  if t.language = lang.code then
    match find texts lang t.source with
    | some l => decide (t.douay ∈ l.douay t.source.book ∧ t.words ≠ [] ∧
        t.words <:+: l.words ∧ (lang = .el → String.intercalate " " l.words = l.text))
    | none => false
  else false

set_option maxRecDepth 24576
set_option maxHeartbeats 24000000

theorem title_matches : ∀ b, (titleSources b).all
    (fun t => Language.all.any (hasTitle t)) = true := by
  intro b
  cases b <;> decide

def SourceTitle (key : Key) (r : Ref) : Prop :=
    key = Key.lord ∧ ∃ t ∈ titleSources r.book, t.douay = r ∧
      ∃ lang l, t.language = lang.code ∧ find texts lang t.source = some l ∧
        t.source ∈ fromDouay texts lang r ∧ t.words ≠ [] ∧
        t.words <:+: l.words ∧ (lang = .el → String.intercalate " " l.words = l.text)

theorem title_source {key : Key} {r : Ref} (h : TitleAt key r) : SourceTitle key r := by
  obtain ⟨eq,t,ht,ref⟩ := h
  have ok := List.all_eq_true.mp (title_matches r.book) t ht
  obtain ⟨lang, _, hit⟩ := List.any_eq_true.mp ok
  unfold hasTitle at hit
  split at hit
  · rename_i code
    split at hit
    · rename_i l found
      obtain ⟨used, ne, words, whole⟩ := of_decide_eq_true hit
      rw [ref] at used
      exact ⟨eq, t, ht, ref, lang, l, code, found,
        (parallel_iff ..).mpr ((mem_toDouay ..).mpr ⟨l, found, used⟩), ne, words, whole⟩
    · contradiction
  · contradiction

theorem source_iff (key : Key) (r : Ref) : SourceTitle key r ↔ TitleAt key r := by
  exact ⟨fun ⟨eq,t,ht,ref,_⟩ => ⟨eq,t,ht,ref⟩, title_source⟩

end Bible.Editions

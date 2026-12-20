import Register.Index

/-!
An excerpt carries the two lists of words and the theorem comparing them.
Only the choice of Douay passage and the page label come from the editorial
crosswalk. The Hebrew address and both offsets come from the quotation type.
-/
namespace Bible.Citations
open Canon Register

structure Excerpt where
  name : Lean.Name
  hebrew : Ref
  offset : Nat
  length : Nat
  sourceList : Lean.Name
  sourceOffset : Nat
  abbreviated : Bool
  imports : List Lean.Name
  words : List String
  sourceWords : List String
  checks : Prop
  proof : ∀ q, words = q ↔ sourceWords = q ∧ checks

def excerpt (name : Lean.Name) (hebrew : Ref) (offset length : Nat)
    (sourceList : Lean.Name) (sourceOffset : Nat) (abbreviated : Bool)
    (uses : List Lean.Name) {a b : List String} {P : Prop}
    (proof : ∀ q, a = q ↔ b = q ∧ P) : Excerpt :=
  ⟨name, hebrew, offset, length, sourceList, sourceOffset, abbreviated, uses, a, b, P, proof⟩

theorem Excerpt.agreement (e : Excerpt) : e.sourceWords = e.words ∧ e.checks :=
  (e.proof _).mp rfl

open Lean Elab Term in
private def window (expr : Expr) : TermElabM (Name × Nat × Nat) := do
  unless expr.isAppOfArity ``Eq 3 && expr.appArg! == .bvar 0 do
    throwError "Expected equality to the proposed word list"
  let take := expr.getAppArgs[1]!
  unless take.isAppOfArity ``List.take 3 && take.appArg!.isAppOfArity ``List.drop 3 do
    throwError "Expected a contiguous list window"
  let drop := take.appArg!
  let some n ← Meta.getNatValue? take.getAppArgs[1]! | throwError "Expected length"
  let some i ← Meta.getNatValue? drop.getAppArgs[1]! | throwError "Expected offset"
  let some k := drop.appArg!.constName? | throwError "Expected a named word list"
  return (privateToUserName k, i, n)

open Lean Elab Term in
elab "excerpt% " decl:ident : term => do
  let name ← resolveGlobalConstNoOverload decl
  let env ← getEnv
  let some (.thmInfo thm) := env.find? name | throwErrorAt decl "Expected a quotation proof"
  unless name.getPrefix == `Bible.Quotations && thm.type.isForall do
    throwErrorAt decl "Expected a theorem in Bible.Quotations"
  let body := thm.type.bindingBody!
  unless body.isAppOfArity ``Iff 2 && body.appArg!.isAppOfArity ``And 2 do
    throwErrorAt decl "Expected a bilateral quotation check"
  let (verse, offset, count) ← window body.appFn!.appArg!
  let (source, start, length) ← window body.appArg!.appFn!.appArg!
  unless count == length && count >= 3 && source.getPrefix.getPrefix == `Talmud do
    throwErrorAt decl "Expected two equal windows of at least three words"
  let ["verse", book, ch, v] := verse.getString!.splitOn "_"
    | throwErrorAt decl "Expected a Hebrew address"
  let some chapter := ch.toNat? | throwError "Expected chapter number"
  let some number := v.toNat? | throwError "Expected verse number"
  let bookId := mkIdent (Name.str `Bible.Canon.Book book)
  let uses := talmudUses env thm.value
  unless !uses.isEmpty && uses.all (·.getPrefix == source.getPrefix) do
    throwErrorAt decl "Missing proof from the cited Talmud module"
  let abbreviated := thm.type.getUsedConstants.any fun k =>
    privateToUserName k == `Bible.Quotations.afterAbbreviation
  elabTerm (← `(excerpt $(quote name) ⟨$bookId, $(quote chapter), $(quote number)⟩
    $(quote offset) $(quote count) $(quote source) $(quote start) $(quote abbreviated)
    $(quote uses) (@$decl))) none

structure Citation where
  text : Excerpt
  page : String
  first : Ref
  further : List Ref

def Citation.refs (c : Citation) := c.first :: c.further

/-- One proof must cover the whole quotation, including any verse division.
The shared declaration must occur in the proof terms on both sides. -/
def companion (table : Table) (c : Citation) (a : Reading) : Bool :=
  c.text.imports.any fun link =>
    decide (link ∈ a.imports) && c.further.all fun r =>
      (readings table r).any fun b => decide (b.name = a.name ∧ link ∈ b.imports)

def paired (table : Table) (c : Citation) : List Reading :=
  (readings table c.first).filter (companion table c)

theorem paired_iff (table : Table) (c : Citation) (a : Reading) :
    a ∈ paired table c ↔ a ∈ readings table c.first ∧
    ∃ link ∈ c.text.imports, link ∈ a.imports ∧
      ∀ r ∈ c.further, ∃ b ∈ readings table r, b.name = a.name ∧ link ∈ b.imports := by
  simp only [paired, List.mem_filter, companion, List.any_eq_true, List.all_eq_true,
    Bool.and_eq_true, decide_eq_true_eq]

def verified (table : Table) (c : Citation) : Bool :=
  c.text.length >= 3 && c.text.words.length == c.text.length &&
  !(paired table c).isEmpty

theorem verified_iff (table : Table) (c : Citation) :
    verified table c = true ↔ 3 ≤ c.text.length ∧ c.text.words.length = c.text.length ∧
      ∃ a ∈ paired table c, a.claim := by
  have proofExists : (∃ a ∈ paired table c, a.claim) ↔ (paired table c).isEmpty = false := by
    cases paired table c with
    | nil => simp
    | cons first tail => exact ⟨fun _ => rfl, fun _ => ⟨first,List.mem_cons_self,first.proof⟩⟩
  simp [verified, proofExists, and_assoc]

end Bible.Citations

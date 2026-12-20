import Lean.Elab.Command
import Lean.Util.FoldConsts

namespace Bible.Register
open Lean

/-- Inspect the elaborated proposition. Only names in the Bible namespace
count, even when a Talmud declaration has the same last component. The
Boolean distinguishes a person from a lexical or geographic entry. -/
def catalogUses (env : Environment) (proposition : Expr) : Array (Name × Bool) := Id.run do
  let mut uses := #[]
  for k in proposition.getUsedConstants do
    let .str ns _ := k | continue
    if ns != `Bible.Catalog then continue
    let some info := env.find? k | continue
    if info.type.isConstOf `Talmud.Person then
      uses := uses.push (k, true)
    else if info.type.isConstOf `Bible.Catalog.Entry then
      uses := uses.push (k, false)
  return uses

/-- Imported Talmud theorems actually used in a proof term. Restrict the
names to public declarations of the form Talmud.Module.theorem. -/
def talmudUses (env : Environment) (proof : Expr) : List Name := Id.run do
  let mut used := #[]
  for k in proof.getUsedConstants do
    if k.getPrefix.getPrefix != `Talmud then continue
    let some (.thmInfo _) := env.find? k | continue
    used := used.push k
  return used.toList

/-- A two-way conclusion may be one part of a conjunction with another
result. Ignore hypotheses, which could themselves contain equivalences. -/
def hasAgreement : Expr → Bool
  | .forallE _ _ rest _ | .letE _ _ _ rest _ | .mdata _ rest => hasAgreement rest
  | .app (.app (.const ``And _) x) y => hasAgreement x || hasAgreement y
  | e => e.isAppOfArity ``Iff 2

end Bible.Register

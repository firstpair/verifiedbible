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

end Bible.Register

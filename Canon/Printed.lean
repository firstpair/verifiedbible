import Canon.Wording
import Canon.Vocabulary
import Lean.Elab.Term

/-! Elaborate a verse into an initial string and a succession of printed
words with their trailing material. Capitalization and punctuation remain
unchanged. The two all-capitals forms in Revelation have no spelling key. -/
namespace Bible.Canon

def splitPrinted (text : String) : String × List (String × String) := Id.run do
  let mut opening := ""
  let mut rest := #[]
  let mut previous := ""
  let mut gap := ""
  let mut candidate := ""
  for c in text.toList ++ ['\x00'] do
    if c.isAlphanum || c = '_' then
      candidate := candidate.push c
    else
      if !candidate.isEmpty then
        if printedForms.contains candidate || candidate = "LORD" || candidate = "GOD" then
          if previous.isEmpty then opening := gap else rest := rest.push (previous,gap)
          previous := candidate
          gap := ""
        else gap := gap ++ candidate
        candidate := ""
      if c != '\x00' then gap := gap.push c
  if previous.isEmpty then opening := gap else rest := rest.push (previous,gap)
  return (opening,rest.toList)

open Lean Elab Term in
private def literal (s : String) (source : Bool) : TermElabM Expr := do
  let (first, rest) := splitPrinted s
  let mut parts := #[]
  for (word, gap) in rest do
    let key ← match printedForms[word]? with
      | none => `(none)
      | some id => do
        let k := mkIdent (Name.str ``Key id)
        `(some $k)
    parts := parts.push (← `((Form.mk $(quote word) $key, $(quote gap))))
  elabTerm (← `(Wording.mk $(quote first) [$parts,*] $(quote source))) none

elab "printed% " s:str : term => literal s.getString false
elab "retained% " s:str : term => literal s.getString true

end Bible.Canon

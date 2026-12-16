namespace Bible.Bethlehem

-- Each row records the start of the six phrases in a single witness.
def readings : List (List Nat) := [
  [8,78,133,157,171,192],
  [10,81,137,161,184,218],
  [5,73,127,150,165,195],
  [14,74,129,153,187,209],
  [16,64,108,133,148,167],
  [0,73,113,137,159,177],
  [6,72,109,135,149,170],
  [10,63,100,127,144,165],
  [14,80,120,161,171,197],
  [14,69,109,150,161,195]]

def ordered : List Nat → Bool
  | [a,b,c,d,e,f] => decide (a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f)
  | _ => false

/-! 2Sa.23.15 2Sa.23.16 2Sa.23.17 1Ch.11.17 1Ch.11.18 1Ch.11.19 | david bethlehem | Do the six selected phrases come in the same order in both accounts?
Follow the three men, the water, the gate, David as recipient, his refusal and the offering. The ten rows are the two accounts in five editions. The reader checks the selected words at the recorded positions. Lean checks the strict order of the positions, leaving the choice of corresponding phrases to the editor. -/
theorem order : readings.length = 10 ∧ readings.all ordered = true := by decide

end Bible.Bethlehem

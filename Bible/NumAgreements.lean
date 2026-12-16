import VerifiedTalmud.KingsCountedFromNisanAndSihon

namespace Bible.NumAgreements
open Talmud

/-! Num.33.38 Deu.1.3 Deu.1.4 | aaron hor-mount moses | How can the fifth and eleventh months both fall in year forty?
The comparison dates Aaron’s death and Moses’ speech from the Exodus. In the shared calendar model the later event stays in that year exactly when it follows Aaron’s death and precedes the next Nisan. -/
theorem calendar (afterDeath beforeNisan : Bool) :
    KingsCountedFromNisanAndSihon.stillFortiethYear afterDeath beforeNisan = true ↔
      afterDeath = true ∧ beforeNisan = true :=
  (KingsCountedFromNisanAndSihon.consequence afterDeath beforeNisan).2

end Bible.NumAgreements

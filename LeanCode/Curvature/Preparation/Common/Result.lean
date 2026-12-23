import Curvature.Preparation.Common.Existence
import Curvature.Terminal.UnitBounds.Result

/-!
# The common preparation

Lemma `st:xt-208:preparation-exists`. The terminal theorem `st:a21-terminal-packet:actual` holds at
every numerical record. Hence the choices of `Preparation/Common/Existence.lean` give a preparation
of `st:xt-208:preparation`, without a hypothesis.
-/

noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Preparation

/-- **Lemma** `st:xt-208:preparation-exists`. There is a common preparation for the main
estimates. -/
theorem exists_preparation.{u,v,w,z} : Nonempty Main.Preparation.{u,v,w,z,0,0} :=
  exists_preparation_from fun E _ _ R => Terminal.UnitBounds.terminal_input E R

end Curvature.Preparation

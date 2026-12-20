import Curvature.Extension.Classical.Pairs
import Curvature.Extension.Radial.Adjoint

/-!
# The two linear constraint operators

Definition 42.2(4), `st:classical-extension:coupled`. The two entries
are the Cartesian weak operators from the radial construction evaluated
at representatives of the correction. The formulas use only weak derivatives
of first and second order and do not involve the positive metric condition.
-/

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace Curvature.Extension.Classical

open Weighted

def L0Raw (z : Correction) (x : X) : SourceValue :=
  WithLp.toLp 2
    (Radial.L ⊤ (matrixField z.val.fst.repr) x, Radial.D ⊤ (matrixField z.val.snd.repr) x)

@[simp] theorem L0Raw_fst (z : Correction) (x : X) :
    (L0Raw z x).fst = Radial.L ⊤ (matrixField z.val.fst.repr) x := rfl

@[simp] theorem L0Raw_snd (z : Correction) (x : X) :
    (L0Raw z x).snd = Radial.D ⊤ (matrixField z.val.snd.repr) x := rfl

end Curvature.Extension.Classical

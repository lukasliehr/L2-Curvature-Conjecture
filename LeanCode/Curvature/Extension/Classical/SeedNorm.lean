import Curvature.Extension.Classical.Seed

/-!
# Size of the seed

Definition 42.2, `st:classical-extension:coupled`. Pairing uses the
Hilbert square sum of the ordered component norms.
-/

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace Curvature.Extension.Classical

def pNorm (q k : X → Sym) : ℝ≥0∞ :=
  ((orderedNorm ⊤ 2 (-1/2) q) ^ 2 + (orderedNorm ⊤ 1 (-3/2) k) ^ 2) ^ (1 / 2 : ℝ)

def Data.seedNorm (d : Data) (c : Choices) : ℝ≥0∞ := pNorm (d.qFree c) (d.kFree c)

theorem pNorm_le (q k : X → Sym) :
    pNorm q k ≤ orderedNorm ⊤ 2 (-1/2) q + orderedNorm ⊤ 1 (-3/2) k := by
  rw [← ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2), pNorm, one_div,
    ENNReal.rpow_inv_rpow two_ne_zero, ENNReal.rpow_two, add_sq]
  exact add_le_add le_self_add le_rfl

end Curvature.Extension.Classical

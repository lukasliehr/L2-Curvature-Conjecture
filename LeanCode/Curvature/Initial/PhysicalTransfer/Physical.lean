import Curvature.Initial.PhysicalTransfer.Gradient

/-!
# The physical metric in normalized coordinates

For `st:physical-metric:word-transfer:normalized`, the order-two
annulus witness acts on the selected extension at scale four.
Transfer its weighted sum to the Sobolev square sum with exactly
one factor √2. The symmetric matrix target carries the induced
nine-entry inner product.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.PhysicalTransfer
open Extension.Classical (X Sym eSym Matrix3 matrixField Choices Setup)
open Parabolic.Graph (Field)
open Sobolev (classicalGradient Gradient gradient_norm_sq axis S₃)
open Inversion (G defect n₀ n₁ N δ)
open Annulus (CutoffInput Parameters)
open Weighted (unweightedNorm weightedNorm)
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

open Extension.Classical (sumNorm)
open Extension.Classical.Interior.Holder (asMatrix)
open Atoms.NormalizedWeights (scaleH)

def interpolation := (√2 * S₃) ^ (1/2:ℝ)

theorem interpolation_pos : 0 < interpolation :=
  Real.rpow_pos_of_pos (mul_pos (by positivity) Sobolev.S₃_pos) _

theorem exponent_bound : Weighted.maxExponent 2 (-1/2) ≤ 1 := by
  refine Finset.sup'_le _ _ fun i _ => ?_
  fin_cases i <;> norm_num

theorem weight_comparison (f : X → Sym) :
    weightedNorm ⊤ 2 (-1/2) f ≤ ENNReal.ofReal (√2) * sumNorm ⊤ 2 (-1/2) f := by
  refine (Weighted.cartesian_comparison ⊤ 2 (-1/2) f).2.2.2.trans ?_
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  rw [Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [exponent_bound])

variable {c : Choices} {S : Setup c} {p : Parameters S} (D : CutoffInput p)
    {C : ℝ} {T : ℕ → ℝ} (H : Annulus.Defects.Conclusion D C T)

def physical (D : CutoffInput p) (x : X) := scaleH D.w.g x - eSym

theorem physical_gradient :
    eLpNorm (classicalGradient D.h) 3 volume =
      eLpNorm (Weighted.ordered ⊤ 1 (physical D)) 3 volume := by
  have hh : ContDiff ℝ ∞ (physical D) := D.physical.smooth.1.sub contDiff_const
  have he : asMatrix ∘ (physical D) = fun x => D.h x - 1 := (Cap.physical_deviation D).symm
  have he' := fun x => gradient_isometry hh asMatrix Annulus.Auxiliary.matrix_norm x
  simp only [he,WaveAtlas.Spatial.gradient_const] at he'
  exact (eLpNorm_congr_norm_ae (.of_forall he')).trans (ordered_first hh _)

include H

theorem physical_weighted :
    weightedNorm ⊤ 2 (-1/2) (physical D) ≤
      ENNReal.ofReal (√2) * (ENNReal.ofReal (T 2) * D.d.η) :=
  (weight_comparison _).trans (mul_le_mul_right
    (le_self_add.trans (H.tame 2 le_rfl).2.2) _)

theorem physical_three :
    eLpNorm (classicalGradient D.h) 3 volume ≤ ENNReal.ofReal interpolation *
      (ENNReal.ofReal (√2) * (ENNReal.ofReal (T 2) * D.d.η)) := by
  have hm : Weighted.MemWeighted ⊤ 2 (-1/2) (physical D) := (D.physical.membership 2).1
  rw [physical_gradient]
  exact hm.metric_three.trans (mul_le_mul_right (physical_weighted D H) _)

end Curvature.Initial.PhysicalTransfer

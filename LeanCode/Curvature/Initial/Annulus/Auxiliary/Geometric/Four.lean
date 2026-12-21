import Curvature.Initial.Annulus.Auxiliary.Geometric.Basic
import Curvature.Analysis.CalderonZygmund.Localization.Arrays
import Curvature.Sharp.SobolevFour

/-!
# Fourth powers on the auxiliary fields

For `st:initial-defects:aux` use the isometric array of Cartesian
matrix entries. The smooth compactly supported Sobolev inequality
and the second-to-sixth interpolation bound suffice here.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Annulus.Auxiliary.Geometric
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (Mat part)
open Sobolev (classicalGradient S₃)
open Elliptic.CZ (matrixArray matrixArray_norm)
set_option maxHeartbeats 450000

def flatten : Mat 3 →L[ℝ] EuclideanSpace ℝ (Fin 3 × Fin 3) :=
  LinearMap.toContinuousLinearMap {
    toFun := matrixArray
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

theorem flatten_norm (f : Field) (p : ℝ≥0∞) :
    eLpNorm (flatten ∘ f) p volume = eLpNorm f p volume :=
  eLpNorm_congr_norm_ae (.of_forall fun x => matrixArray_norm (f x))

variable {f : Field} {A : ℝ}

theorem flatten_deriv (hf : ContDiff ℝ (∞:ℕ∞ω) f) (i : Fin 3) :
    (fun x => classicalGradient (flatten ∘ f) x i) = flatten ∘ part i f := by
  funext x
  exact DFunLike.congr_fun (flatten.hasFDerivAt.comp x
    (hf.differentiable (by simp) x).hasFDerivAt).fderiv (Sobolev.axis i)

theorem gradient_bound (hf : ContDiff ℝ (∞:ℕ∞ω) f) (hc : HasCompactSupport f)
    (hA : 0 ≤ A) (hb : ∀ i, eLpNorm (part i f) 2 volume ≤ ENNReal.ofReal A) :
    eLpNorm (classicalGradient (flatten ∘ f)) 2 volume ≤ ENNReal.ofReal (2*A) := by
  have hh : ContDiff ℝ 1 (flatten ∘ f) := (flatten.contDiff.comp hf).of_le (by simp)
  have hk : HasCompactSupport (flatten ∘ f) := hc.comp_left (map_zero flatten)
  have hm := Sobolev.classicalGradient_memLp hh hk 2
  rw [← ENNReal.toReal_le_toReal hm.2.ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [Sobolev.eLpNorm_gradient_sq hm]
  simp_rw [flatten_deriv hf,flatten_norm]
  refine le_trans (b := ∑ _ : Fin 3, A^2) (Finset.sum_le_sum fun i _ =>
    pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_le_of_le_ofReal hA (hb i)) 2) ?_
  simp
  nlinarith [sq_nonneg A]

theorem four (hf : ContDiff ℝ (∞:ℕ∞ω) f) (hc : HasCompactSupport f)
    (hA : 0 ≤ A) (h₂ : eLpNorm f 2 volume ≤ ENNReal.ofReal A)
    (hb : ∀ i, eLpNorm (part i f) 2 volume ≤ ENNReal.ofReal A) :
    eLpNorm f 4 volume ≤ ENNReal.ofReal (8*A) := by
  have hh : ContDiff ℝ 1 (flatten ∘ f) := (flatten.contDiff.comp hf).of_le (by simp)
  have h₆ := Sobolev.sobolev_three_smooth hh (hc.comp_left (map_zero flatten))
  rw [flatten_norm] at h₆
  have hs : S₃ ≤ 4 := by
    rw [Sobolev.S₃]
    exact div_le_self (by norm_num) (Real.one_le_sqrt.mpr (by norm_num))
  have hs' : eLpNorm f 6 volume ≤ ENNReal.ofReal (8*A) := by
    refine h₆.trans ((mul_le_mul' (ENNReal.ofReal_le_ofReal hs)
      (gradient_bound hf hc hA hb)).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  apply (ENNReal.pow_le_pow_left_iff (by decide : (4:ℕ) ≠ 0)).mp
  refine (Sharp.SobolevFour.interpolate hf.continuous.aestronglyMeasurable).trans ?_
  rw [pow_succ' _ 3]
  exact mul_le_mul' (h₂.trans (ENNReal.ofReal_le_ofReal (by linarith)))
    (pow_le_pow_left₀ zero_le hs' 3)

end Curvature.Initial.Annulus.Auxiliary.Geometric

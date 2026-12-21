import Curvature.Initial.FirstOrder.Chart
import Curvature.Initial.ProductTrace
import Curvature.Sobolev.PlanarProducts

/-!
# Product traces and the fourth power inequality

For `st:fd067-1:graph-first-order`, the trace lemma supplies a
continuous half-order path with the same representative on every
leaf. The four-norm constant is the plane embedding constant.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Real
noncomputable section

namespace Curvature.Initial.FirstOrder
open Parabolic.Graph (Label Plane)
open Continuity (times box)
open Sobolev (Hs)

variable {E : Type*} [NormedAddCommGroup E]

theorem four_of_two_six {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u : X → E} {A : ℝ≥0∞} (hu : AEStronglyMeasurable u μ)
    (h₂ : eLpNorm u 2 μ ≤ A) (h₆ : eLpNorm u 6 μ ≤ A) : eLpNorm u 4 μ ≤ A := by
  have h₃ := eLpNorm_norm_rpow (μ := μ) (p := 2) u (by norm_num : (0:ℝ) < 3)
  have h₄ := eLpNorm_norm_rpow (μ := μ) (p := 1) u (by norm_num : (0:ℝ) < 4)
  norm_num [Real.rpow_ofNat, ENNReal.rpow_ofNat] at h₃ h₄
  have he : (fun x => ‖u x‖ ^ 4) = (fun x => ‖u x‖) • (fun x => ‖u x‖ ^ 3) :=
    funext fun _ => pow_succ' _ 3
  apply (ENNReal.pow_le_pow_left_iff (by decide : (4:ℕ) ≠ 0)).mp
  rw [← h₄,he,pow_succ' A 3]
  refine (eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1)
    (f := fun x => ‖u x‖ ^ 3) (hu.norm.pow 3)
    hu.norm).trans ?_
  rw [h₃,eLpNorm_norm]
  exact mul_le_mul' h₂ (ENNReal.pow_le_pow_left h₆)

def planeCost : ℝ≥0∞ := ENNReal.ofReal (Sharp.PlaneSobolev.C (1/2))

theorem planeCost_finite : planeCost < ⊤ := ENNReal.ofReal_lt_top

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem traces {b : ℝ} (hb : -1 ≤ b) {u : Label → E}
    (hu : ContDiffOn ℝ 1 u (box b))
    (hf : MemLp u 2 (product b)) (hd : MemLp (ProductTrace.diff u) 2 (product b)) :
    ∃ z : C(times b,Hs.realSpace (1/2) 2 E),
      (∀ t : times b, ⇑(Hs.realPhysical (by norm_num) (z t)) =ᵐ[volume] fun y => u (t,y)) ∧
      ‖z‖ₑ ≤ 2 * (eLpNorm u 2 (product b) + eLpNorm (ProductTrace.diff u) 2 (product b)) := by
  rw [← slab_eq] at hf hd ⊢
  obtain ⟨z,hz,hn⟩ := ProductTrace.real (by linarith : 1 ≤ b-(-2)) hu hf hd
  refine ⟨z,hz,?_⟩
  rw [← ofReal_norm]
  have hh := hn.trans (mul_le_mul_of_nonneg_right
    (by rw [Real.sqrt_le_iff]; norm_num : √2 ≤ (2:ℝ)) (by positivity))
  simpa only [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat,
    ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hf.2.ne,ENNReal.ofReal_toReal hd.2.ne] using ENNReal.ofReal_le_ofReal hh

theorem leaf_norms {u : Plane → E} {z : Hs.realSpace (1/2) 2 E}
    (he : ⇑(Hs.realPhysical (by norm_num) z) =ᵐ[volume] u) :
    eLpNorm u 2 volume ≤ ‖z‖ₑ ∧ eLpNorm u 4 volume ≤ planeCost * ‖z‖ₑ := by
  rw [← eLpNorm_congr_ae he,← eLpNorm_congr_ae he]
  refine ⟨?_,Sharp.PlaneSobolev.real_four z⟩
  rw [← Lp.enorm_def,← ofReal_norm,← ofReal_norm,Hs.realPhysical_norm]
  exact ENNReal.ofReal_le_ofReal (Hs.physical_norm_le _ z.val)

end Curvature.Initial.FirstOrder

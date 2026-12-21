import Curvature.Restart.WeightedData.Basic
import Curvature.Restart.WeightedExterior.Parts

/-!
# Ordered derivatives and integrability of the compact energy

The equalities count both orders of the Hessian. Neither the
evolution equation nor the lapse is needed at the terminal slice.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.Exterior
open RicciCoordinates (Γ part ricci)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

open Transport (K_apply H_apply smooth_K smooth_H)
open Extension.Ball.Density (D₁ D₂)
variable {R A : ℝ} {g k : X → Mat} {m : X → ℝ} {x : X}

theorem D_K (hk : ContDiffOn ℝ ∞ k (exterior R)) (hx : x ∈ exterior R) :
    ‖D 1 k x‖ = ‖Karray k x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [D_one,Sobolev.gradient_norm_sq,EuclideanSpace.real_norm_sq_eq]
  simp only [Fintype.sum_prod_type,frobenius_norm_sq,Karray,WithLp.ofLp_toLp,K_apply hk hx]
  rfl

theorem D_H (hg : ContDiffOn ℝ ∞ g (exterior R)) (hx : x ∈ exterior R) :
    ‖D 2 g x‖ = 2 * ‖Harray g x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [D_sq,mul_pow,EuclideanSpace.real_norm_sq_eq,
    ← (Fin.consEquiv (fun _ : Fin 2 => Idx)).sum_comp,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,Finset.mul_sum,Harray,WithLp.ofLp_toLp,H_apply hg hx]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← (Fin.consEquiv (fun _ : Fin 1 => Idx)).sum_comp,Fintype.sum_prod_type]
  simp only [Fintype.sum_unique,frobenius_norm_sq]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  change (RicciCoordinates.hess g x p r i j)^2 = _
  ring

theorem continuous_Karray (hk : ContDiffOn ℝ ∞ k (exterior R)) :
    ContinuousOn (Karray k) (exterior R) :=
  (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr fun _ =>
    (smooth_K hk _ _ _).continuousOn)

theorem continuous_Harray (hg : ContDiffOn ℝ ∞ g (exterior R)) :
    ContinuousOn (Harray g) (exterior R) :=
  (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr fun _ =>
    (smooth_H hg _ _ _ _).continuousOn)

theorem continuous_Usq (hg : ContDiffOn ℝ ∞ g (exterior R)) (hk : ContDiffOn ℝ ∞ k (exterior R)) :
    ContinuousOn (Usq g k) (exterior R) :=
  ((((Weighted.weight_smooth.continuous.continuousOn.inv₀
    (fun x _ => (Weighted.weight_pos x).ne')).pow _).mul
      ((hg.continuousOn.sub continuousOn_const).norm.pow _)).add
        ((D_continuous hg 1).norm.pow _)).add (hk.continuousOn.norm.pow _)

theorem continuous_Wsq (hg : ContDiffOn ℝ ∞ g (exterior R)) (hk : ContDiffOn ℝ ∞ k (exterior R)) :
    ContinuousOn (Wsq g k) (exterior R) :=
  ((Weighted.weight_smooth.continuous.continuousOn.pow _).mul
    (((continuous_Karray hk).norm.pow _).add ((continuous_Harray hg).norm.pow _))).add
      (continuous_Usq hg hk)

theorem integrable_sizeSq (hg : ContDiffOn ℝ ∞ g (exterior R)) (hk : ContDiffOn ℝ ∞ k (exterior R))
    (hm : Multiplier R A m) :
    Integrable (fun x => ζ m x ^ 2 * Wsq g k x) (vol (exterior R)) := by
  refine integrable_supported (((hm.smooth.continuousOn.div
    Weighted.weight_smooth.continuous.continuousOn
    (fun x _ => (Weighted.weight_pos x).ne')).pow _).mul (continuous_Wsq hg hk))
      ⟨tsupport m,hm.compact,hm.support,fun y _ hy => ?_⟩
  simp [ζ,image_eq_zero_of_notMem_tsupport hy]

end Curvature.Restart.Exterior

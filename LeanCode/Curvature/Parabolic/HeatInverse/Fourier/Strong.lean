import Curvature.Parabolic.HeatInverse.Fourier.Projection

/-!
# Strong convergence and orthogonality

At any order the weighted coordinates of the projection are just
the original L² coordinates times a real indicator. Use one fixed
representative of the original class for the dominating function.
-/

open Set Filter MeasureTheory FourierTransform
open scoped ENNReal Real Topology InnerProductSpace ComplexConjugate
noncomputable section

namespace Curvature.Parabolic.HeatInverse
open Sobolev (Domain Hs weight weight_pos Complexified)

set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 140000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ} {s : ℝ}

namespace Spectral

theorem project_stored (n : ℕ) (x : Hs s d E) :
    ⇑(projection s d E n x).stored =ᵐ[volume] fun ξ => low n ξ • x.stored ξ := by
  filter_upwards [project_frequency n x] with ξ hξ
  rw [← Hs.recover,hξ,← x.recover,smul_comm]

theorem square_error (n : ℕ) (x : Hs s d E) :
    ‖projection s d E n x - x‖ ^ 2 =
      ∫ ξ : Domain d, if lambda ξ ≤ n then 0 else ‖x.stored ξ‖ ^ 2 := by
  change ‖(projection s d E n x).stored - x.stored‖^2 = _
  rw [Sobolev.l2_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [project_stored n x,Lp.coeFn_sub (projection s d E n x).stored x.stored]
    with ξ hξ hh
  rw [hh,Pi.sub_apply,hξ,low]
  split <;> simp

theorem strong (x : Hs s d E) :
    Tendsto (fun n => projection s d E n x) atTop (𝓝 x) := by
  let f (n : ℕ) (ξ : Domain d) := if lambda ξ ≤ n then (0:ℝ) else ‖x.stored ξ‖^2
  have hm (n) : AEStronglyMeasurable (f n) volume := by
    have hc : Measurable (lambda (d := d)) := by unfold lambda; fun_prop
    exact (measurable_const.ite (measurableSet_le hc measurable_const)
      ((Lp.stronglyMeasurable x.stored).norm.measurable.pow_const 2)).aestronglyMeasurable
  have hb (n) : ∀ᵐ ξ ∂volume, ‖f n ξ‖ ≤ ‖x.stored ξ‖^2 := by
    filter_upwards with ξ
    unfold f
    split <;> simp [Real.norm_of_nonneg (sq_nonneg _)]
  have ht : ∀ᵐ ξ ∂volume, Tendsto (fun n => f n ξ) atTop (𝓝 0) := by
    filter_upwards with ξ
    obtain ⟨k,hk⟩ := exists_nat_ge (lambda ξ)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    exact (if_pos (hk.trans (Nat.cast_le.mpr hn))).symm
  have hh := tendsto_integral_of_dominated_convergence (fun ξ => ‖x.stored ξ‖^2) hm
    (Sobolev.l2_sq_integrable x.stored) hb ht
  rw [integral_zero] at hh
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hs : Tendsto (fun n => ‖projection s d E n x - x‖ ^ 2) atTop (𝓝 0) :=
    hh.congr' (.of_forall fun n => (square_error n x).symm)
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hs.sqrt

theorem middle (x : Hs (s+1) d E) :
    Tendsto (fun n => Hs.lower (by linarith : s+1 ≤ s+2)
      (lift s d E n (Hs.lower (by linarith : s ≤ s+1) x))) atTop (𝓝 x) :=
  (strong x).congr' (.of_forall fun n => (middle_eq n x).symm)

theorem projection_selfAdjoint (n : ℕ) (x y : Hs s d E) :
    ⟪projection s d E n x,y⟫_ℂ = ⟪x,projection s d E n y⟫_ℂ := by
  change ⟪(projection s d E n x).stored,y.stored⟫_ℂ =
    ⟪x.stored,(projection s d E n y).stored⟫_ℂ
  rw [L2.inner_def,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [project_stored n x,project_stored n y] with ξ hx hy
  rw [hx,hy,low]
  split <;> simp

end Spectral
end Curvature.Parabolic.HeatInverse

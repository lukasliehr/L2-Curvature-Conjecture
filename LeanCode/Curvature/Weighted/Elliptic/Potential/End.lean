import Curvature.Weighted.Elliptic.Potential.Split
import Curvature.Weighted.Elliptic.Potential.Power

/-!
# Both exterior norms of the intrinsic potential

The density factors at exponents two and four combine with the
two inverse metric coefficients to give the respective powers
11/4 and 19/8 of the ellipticity parameter in `st:fd016-2:potential`.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic.JacobiData
local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g k : BilinearField I M} {hg : IsRiemannian I g}
    (D : JacobiData M)

def weightedEndCost :=
  ENNReal.ofReal (D.Λ ^ (11/4:ℝ)) * Far.productCost D.core.R₀ D.B D.K₀

def fourthEndCost :=
  ENNReal.ofReal (D.Λ ^ (19/8:ℝ)) * Far.powerCost D.B D.K₀ 8 ^ 2

theorem weightedEndCost_finite : D.weightedEndCost < ⊤ :=
  ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Far.productCost_finite D.core.radius _ _)

theorem fourthEndCost_finite : D.fourthEndCost < ⊤ := by
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  have h := Far.powerCost_finite (by norm_num : (2:ℝ) ≤ 8) D.B D.K₀
  finiteness

namespace Member
variable {D} (h : D.Member hg k)

include h in
theorem k_bound (x : X) (hx : x ∈ exterior D.core.R₀) :
    ‖WaveAtlas.array D.endChart k x‖ ≤ D.K₀ :=
  h.value (.inl D.index) x ((D.core.end_mem D.index).mpr hx)

variable [MeasurableSpace M] [BorelSpace M]

theorem weighted_end :
    eLpNorm (fun p => D.core.w p * potential hg k p) 2 (h.atlas.μ.restrict D.tail) ≤
      D.weightedEndCost := by
  refine (h.tail_estimate _ 2).trans ?_
  have hh := Far.product D.core.radius h.end_k.1 h.end_k.2 h.k_bound
  have he : ∀ᵐ x ∂vol (exterior (2*D.core.R₀)),
      ‖((fun p => D.core.w p * potential hg k p) ∘ D.endChart.symm) x‖ ≤
        D.Λ^2 * ‖weight x * ‖WaveAtlas.array D.endChart k x‖^2‖ := by
    filter_upwards [ae_restrict_mem (exterior (2*D.core.R₀)).isOpen.measurableSet] with x hx
    have hu := h.potential_chart (.inl D.index) (D.tail_mem hx)
    have hw := D.core.w_end D.index x (le_of_lt (show 2*D.core.R₀ < ‖x‖ from hx))
    change D.core.w (D.endChart.symm x) = weight x at hw
    rw [Function.comp_apply,hw,Real.norm_of_nonneg (mul_nonneg (weight_pos _).le
      (potential_nonneg ..)),Real.norm_of_nonneg (mul_nonneg (weight_pos _).le (sq_nonneg _)),
      mul_left_comm (D.Λ^2)]
    exact mul_le_mul_of_nonneg_left hu (weight_pos _).le
  refine (mul_le_mul_right ((eLpNorm_le_mul_eLpNorm_of_ae_le_mul he 2).trans
    (mul_le_mul_right hh _)) _).trans_eq ?_
  have hΛ := zero_lt_one.trans_le D.one
  rw [← mul_assoc,← ENNReal.ofReal_mul (Real.rpow_nonneg hΛ.le _),
    ← Real.rpow_two,← Real.rpow_add hΛ,weightedEndCost]
  norm_num

theorem fourth_end :
    eLpNorm (potential hg k) 4 (h.atlas.μ.restrict D.tail) ≤ D.fourthEndCost := by
  refine (h.tail_estimate _ 4).trans ?_
  have hs : (exterior (2*D.core.R₀) : Set X) ⊆ exterior D.core.R₀ := fun x hx =>
    (by linarith [D.core.radius] : D.core.R₀ < 2*D.core.R₀).trans hx
  have hh := Far.fourth h.end_k.1 h.end_k.2 h.k_bound
  have he : ∀ᵐ x ∂vol (exterior (2*D.core.R₀)),
      ‖(potential hg k ∘ D.endChart.symm) x‖ ≤ D.Λ^2 * ‖‖WaveAtlas.array D.endChart k x‖^2‖ := by
    filter_upwards [ae_restrict_mem (exterior (2*D.core.R₀)).isOpen.measurableSet] with x hx
    rw [Function.comp_apply,Real.norm_of_nonneg (potential_nonneg ..),Real.norm_of_nonneg (sq_nonneg _)]
    exact h.potential_chart (.inl D.index) (D.tail_mem hx)
  refine (mul_le_mul_right ((eLpNorm_le_mul_eLpNorm_of_ae_le_mul he 4).trans
    (mul_le_mul_right ((eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hs)).trans hh) _))
    _).trans_eq ?_
  have hΛ := zero_lt_one.trans_le D.one
  rw [← mul_assoc,← ENNReal.ofReal_mul (Real.rpow_nonneg hΛ.le _),
    ← Real.rpow_two,← Real.rpow_add hΛ,fourthEndCost]
  norm_num

end Member
end Curvature.Weighted.Elliptic.JacobiData

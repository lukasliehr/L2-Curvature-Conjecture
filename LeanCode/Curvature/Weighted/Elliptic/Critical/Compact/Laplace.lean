import Curvature.Weighted.Elliptic.Critical.Compact.Product
import Curvature.Weighted.Euclidean.Solution
import Curvature.Weighted.Sums

/-!
# The inner flat Laplacian bound in the end charts

Step 3 of `sc:weighted-elliptic:scalar-critical`. The topological
support lies strictly outside the inner sphere. On its complement
at smaller radii all weak derivatives vanish. Retain the Euclidean
trace constant and the precise weight at the outer radius.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace Module
open scoped ENNReal Manifold ContDiff Topology Distributions Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Weighted.Elliptic

open Hilbert.ManifoldEnergy (covector)
open Harmonic (metricMatrix volumeMeasure)
open Sobolev (classicalGradient axis)
local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    {R Λ : ℝ} {C : ℝ≥0∞}


namespace Recovery

open Mixed (unitIndex)

theorem euclidean_trace (z : X → ℝ) (x : X) :
    ‖Euclidean.laplace z x‖ ≤ √3 * ‖hessian ⊤ z x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  have he := norm_sum_sq (fun i => hessian ⊤ z x i i)
  rw [Nat.cast_ofNat] at he
  rw [mul_pow,Real.sq_sqrt (by norm_num),PiLp.norm_sq_eq_of_L2]
  exact he.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (hessian ⊤ z x i) i) 2) (by norm_num))

def traceCost (R : ℝ) := ENNReal.ofReal (√3 * √(1+4*R^2))

theorem laplace_inner {r : ℝ} {z : X → ℝ} (hz : LocalSobolev ⊤ 2 z)
    (he : ∀ x : X, ‖x‖ < r → z x = 0) (R : ℝ) :
    eLpNorm (fun x => weight x * Euclidean.laplace z x) 2
      (volume.restrict (Metric.closedBall 0 (2*R))) ≤
      traceCost R * size ⊤ 2 ({x | r ≤ ‖x‖} ∩ Metric.closedBall 0 (2*R)) z := by
  let B := Metric.closedBall (0:X) (2*R)
  let K := {x : X | r ≤ ‖x‖} ∩ B
  have hm : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hk : MeasurableSet K := (isClosed_le continuous_const continuous_norm).measurableSet.inter hm
  let f (x : X) := weight x * Euclidean.laplace z x
  have h₀ (i : Fin 3) : ∀ᵐ x ∂volume, ‖x‖ < r → hessian ⊤ z x i i = 0 := by
    have hh := hz.vanish (V := ball r) le_top
      ((ae_restrict_mem (ball r).isOpen.measurableSet).mono fun x hx => he x hx)
      (α := unitIndex i + unitIndex i) (by simp)
    exact (ae_restrict_iff' (ball r).isOpen.measurableSet).mp hh
  have hh : eLpNorm f 2 (volume.restrict B) = eLpNorm f 2 (volume.restrict K) := by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hm,← eLpNorm_indicator_eq_eLpNorm_restrict hk]
    apply eLpNorm_congr_ae
    filter_upwards [ae_all_iff.mpr h₀] with x hx
    by_cases h : r ≤ ‖x‖
    · by_cases hb : x ∈ B
      · exact (indicator_of_mem hb f).trans (indicator_of_mem (show x ∈ K from ⟨h,hb⟩) f).symm
      · exact (indicator_of_notMem hb f).trans
          (indicator_of_notMem (show x ∉ K from fun hh => hb hh.2) f).symm
    have hfx : f x = 0 := by
      unfold f
      rw [Euclidean.laplace,Curvature.Elliptic.laplacian,
        Finset.sum_eq_zero (fun i _ => hx i (not_le.mp h)),mul_zero]
    simp [K,h,hfx,Set.indicator]
  refine hh.trans_le (le_trans ?_ (mul_le_mul_right (show eLpNorm (hessian ⊤ z) 2
    (volume.restrict K) ≤ size ⊤ 2 K z from le_of_sq_eNorm (by rw [two_sq]; exact le_add_self)) _))
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul _ 2
  filter_upwards [ae_restrict_mem hk] with x hx
  have hb : ‖x‖ ≤ 2*R := by simpa [B,Metric.mem_closedBall] using hx.2
  have hw : weight x ≤ √(1+4*R^2) := by
    apply Real.sqrt_le_sqrt
    nlinarith [pow_le_pow_left₀ (norm_nonneg x) hb 2]
  unfold f
  rw [norm_mul,Real.norm_of_nonneg (weight_pos x).le]
  exact (mul_le_mul hw (euclidean_trace z x) (norm_nonneg _) (Real.sqrt_nonneg _)).trans_eq
    (by ring)

end Recovery

namespace CoreAtlas

variable (A : CoreAtlas M) {u : M → ℝ}

theorem end_trace (hu : LocalScalar 2 u) (R : ℝ) (i : Fin A.ne) :
    eLpNorm (fun x => weight x * Euclidean.laplace (A.scalarPiece u (.inl i)) x) 2
      (volume.restrict (Metric.closedBall 0 (2*R))) ≤
      Recovery.traceCost R * Recovery.size ⊤ 2 (A.compactK R (.inl i))
        (A.scalarPiece u (.inl i)) := by
  apply Recovery.laplace_inner (r := A.innerRadius i) (A.scalarPiece_local hu _)
  intro x hx
  exact A.piece_off _ _ (fun h => hx.not_ge (le_of_lt (A.innerRadius_support i h)))

theorem core_fourier (hu : LocalScalar 2 u) (R : ℝ) (i : Fin A.nc) :
    coreSq 2 (A.scalarPiece u (.inr i)) ^ (1/2:ℝ) ≤
      4 * Recovery.size ⊤ 2 (A.compactK R (.inr i)) (A.scalarPiece u (.inr i)) := by
  refine Recovery.core_compact (A.scalarPiece_local hu _) (isCompact_closedBall _ _) ?_
  intro x hx
  apply A.piece_off
  rintro ⟨p,hp,rfl⟩
  exact hx (Metric.ball_subset_closedBall (A.core_support i hp).2)

end CoreAtlas
end Curvature.Weighted.Elliptic

import Curvature.Optical.ParallelFrame.Coordinate.Derivative

/-!
# Ray bounds for the Christoffel symbols and the null form

For `st:fd096-1:frame-coordinate` the same label function bounds
the initial arrays, the time integral of the spatial variation
and the increment of each coefficient of χ in the parallel frame.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical

open Sharp (X time)
open Sobolev (axis)
open SectionCurl.Commutator (Γ B D_smooth T)

namespace ParallelFrame

def gammaCost (Λ : ℝ) := 4 * (6*Λ + 48*Λ^4)

theorem gammaCost_pos {Λ : ℝ} (h : 1 ≤ Λ) : 0 < gammaCost Λ := by
  unfold gammaCost
  positivity

end ParallelFrame

namespace BroadFace

open ParallelFrame (gammaCost on_ray increment)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s η h K₀ Λ : ℝ} (H : BroadFace s η h K₀ Λ E M) {z : ℝ × X}

local notation "J" => Time.Domain.closedInterval H.d.lt
local notation "D" => ClosedData.cylinder 0 s X

theorem initialGradient_le (x : X) : ‖H.initialGradient x‖ ≤ H.coordinateMajorant x :=
  ((le_add_of_nonneg_right (H.length_nonneg H.χ (0,x))).trans
    (le_add_of_nonneg_right (show 0 ≤ H.frameDerivative (0,x) from Real.sqrt_nonneg _))).trans
    (le_add_of_nonneg_right (integral_nonneg (fun _ => H.weight_nonneg _)))

theorem initialDerivative_le (x : X) : H.frameDerivative (0,x) ≤ H.coordinateMajorant x :=
  (le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (H.length_nonneg _ _))).trans
    (le_add_of_nonneg_right (integral_nonneg (fun _ => H.weight_nonneg _)))

theorem integral_le (x : X) :
    (∫ t, H.weight (t,x) ∂time s) ≤ H.coordinateMajorant x :=
  le_add_of_nonneg_left (add_nonneg (add_nonneg (norm_nonneg _) (H.length_nonneg _ _))
    (Real.sqrt_nonneg _))

theorem pairField_le (hz : z ∈ D) (i j : Fin 2) :
    |H.pairField H.χ i j z| ≤ H.coordinateMajorant z.2 := by
  have hc : ContinuousOn (H.pairField (H.Dt H.χ) i j) D :=
    (D_smooth («J» := J) T (H.χ_pair_smooth i j)).continuousOn.congr
      fun _ hq => (H.χ_pair_rate hq i j).symm
  have h := increment (u := fun r => H.pairField H.χ i j (r,z.2)) hz.1 zero_le_one
    (on_ray H.weight_continuous z.2) (fun _ _ => H.weight_nonneg _)
    (fun _ ht => H.χ_pair_derivative ht z.2 i j) (on_ray hc z.2) (fun r hr => by
      rw [one_mul,Real.norm_eq_abs]
      have hΛ := H.one_le
      exact (H.frame_two_le (z := (r,z.2)) (ClosedData.mem hr) (H.Dt H.χ) i j).trans
        (le_add_of_nonneg_left (add_nonneg
          (mul_nonneg (zero_le_one.trans hΛ) (H.length_nonneg _ _))
          (mul_nonneg (H.length_nonneg _ _) (H.length_nonneg _ _)))))
  rw [one_mul,Real.norm_eq_abs] at h
  have h₀ := H.frame_two_le (H.initial z.2) H.χ i j
  change |H.pairField H.χ i j (0,z.2)| ≤ _ at h₀
  unfold coordinateMajorant
  have hd : 0 ≤ H.frameDerivative (0,z.2) := Real.sqrt_nonneg _
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp h).1,(abs_le.mp h₀).1,hd,norm_nonneg (H.initialGradient z.2)],
    by linarith only [(abs_le.mp h).2,(abs_le.mp h₀).2,hd,norm_nonneg (H.initialGradient z.2)]⟩

theorem χ_bound (hz : z ∈ D) : H.length H.χ z ≤ 2 * H.coordinateMajorant z.2 := by
  have hp := H.coordMajorant_nonneg z.2
  apply le_of_sq_le_sq _ (by positivity)
  have he := ParallelFrame.length_sq (H.evolution.orthogonal hz.1 z.2) (H.χ z)
  refine he.trans_le ((Finset.sum_le_sum (g := fun _ => ∑ _ : Fin 2,
    H.coordinateMajorant z.2^2) fun i _ => Finset.sum_le_sum fun j _ => ?_).trans_eq ?_)
  · simpa only [pairField,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (H.pairField_le hz i j) 2
  · simp
    ring

theorem christoffel_bound (hz : z ∈ D) (i j : Fin 2) :
    ‖Γ H.γ z (axis i) (axis j)‖ ≤ (6*Λ + 48*Λ^4) * H.coordinateMajorant z.2 := by
  have hΛ := H.one_le
  have he := (D_smooth T H.transport.commutator_metric.Γ_smooth).continuousOn
  have hc : ContinuousOn (fun q => B J H.γ q (axis i) (axis j)) D :=
    (he.clm_apply continuousOn_const).clm_apply continuousOn_const
  have h := increment (u := fun t => Γ H.γ (t,z.2) (axis i) (axis j)) hz.1
    (by positivity : 0 ≤ 48*Λ^4) (on_ray H.weight_continuous z.2) (fun _ _ => H.weight_nonneg _)
    (v := fun t => B J H.γ (t,z.2) (axis i) (axis j))
    (fun t ht => H.transport.commutator_metric.variation_deriv (z := (t,z.2))
      (ClosedData.mem ht) _ _) (on_ray hc z.2)
    (fun t ht => H.variation_bound (z := (t,z.2)) (ClosedData.mem ht) i j)
  have h₀ := H.gamma_initial z.2 i j
  rw [show (H.P 0).g = SectionCurl.Commutator.slice H.γ 0 from
    funext (H.P_g (left_mem_Icc.mpr H.time.1.le))] at h₀
  rw [add_mul,add_comm]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add
    (h.trans (mul_le_mul_of_nonneg_left (H.integral_le z.2) (by positivity)))
    (h₀.trans (mul_le_mul_of_nonneg_left (H.initialGradient_le z.2) (by positivity))))

theorem connectionArray_bound (hz : z ∈ D) :
    ‖H.connectionArray z‖ ≤ gammaCost Λ * H.coordinateMajorant z.2 := by
  have hΛ := H.one_le
  have hp := H.coordMajorant_nonneg z.2
  rw [gammaCost,mul_assoc]
  refine ParallelFrame.triple_le (by positivity) fun i k j => ?_
  rw [H.connectionArray_on hz]
  exact (PiLp.norm_apply_le _ k).trans (H.christoffel_bound hz i j)

end BroadFace
end Curvature.Optical

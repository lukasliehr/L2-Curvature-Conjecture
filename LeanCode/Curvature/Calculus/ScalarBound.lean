import Curvature.Introduction.Size
import Curvature.Geometry.ThreeCurvature
import Curvature.Measure.Mollifier

/-!
# Fourth power from the scalar constraint

Lemma `st:fe189-1:scalar-bound`. Trace in a spatial orthonormal
basis, use the three diagonal terms of the squared Ricci tensor
length, and take extended norms on the completed spatial measure.
No finiteness of the Ricci integral is required.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature
open Harmonic (X)

local notation "I" => 𝓘(ℝ,X)
local notation "b₀" => EuclideanSpace.basisFun (Fin 3) ℝ

namespace IsRiemannian

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g k : BilinearField I M} (hg : IsRiemannian I g)

theorem scalar_sq_le_ricci (p : M) :
    hg.scalar p ^ 2 ≤ 3 * hg.tensorNorm (hg.ricciJetTensor 0 p) ^ 2 := by
  letI := tangent_finite I p
  obtain ⟨b,hb⟩ := hg.frame_three p (by simp [Harmonic.X])
  have he (i j) : hg.flat p (b i) (b j) = if i = j then 1 else 0 := hb i j
  have ht := (hg.signed_traces (ε := fun _ => 1) (b := b) (by simp) hb).2
  simp only [one_mul] at ht
  let R (i j : Fin 3) := hg.ricciValue p (b i) (b j)
  have hn : hg.tensorNorm (hg.ricciJetTensor 0 p) ^ 2 = ∑ i, ∑ j, R i j ^ 2 := by
    rw [Bochner.tensorNorm_sq,Tensor.metricPair_ortho he,Bochner.sum_rank_two]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [sq,Tensor.components_eq_evaluate,← Tensor.covariant_apply,
      SmoothMetric.ricciJetTensor,LinearEquiv.apply_symm_apply]
    have hv : b ∘ ![i,j] = ![b i,b j] := by funext l; fin_cases l <;> rfl
    rw [hv]
    rfl
  rw [ht,hn]
  change (∑ i, R i i) ^ 2 ≤ _
  calc
    _ ≤ 3 * ∑ i, R i i ^ 2 := by
      simp only [Fin.sum_univ_three]
      nlinarith [sq_nonneg (R 0 0 - R 1 1),sq_nonneg (R 1 1 - R 2 2),sq_nonneg (R 2 2 - R 0 0)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
      Finset.single_le_sum (f := fun j => R i j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
        (by norm_num)

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

/-- Completed and Borel whole-space norms for a smooth tensor agree. -/
theorem tensorLp_two_eq_tensorL2 {q : ℕ} {F : Tensor.Field X M 0 q}
    (hF : Coarea.RegularTensor I Initial.basis ∞ F) :
    hg.tensorLp b₀ 2 univ F = hg.tensorL2 F := by
  rw [tensorLp,scalarLp_univ]
  exact eLpNorm_completion_eq (μ := Harmonic.volumeMeasure hg)
    (hg.continuous_tensorNorm_regular hF).aestronglyMeasurable 2

theorem scalar_bound (he : ∀ p, hg.scalar p = Initial.normSq hg k p) :
    hg.scalarLp b₀ 2 univ (Initial.normSq hg k) = hg.tensorLp b₀ 4 univ (Tensor.ofFormField k) ^ 2 ∧
    hg.tensorLp b₀ 4 univ (Tensor.ofFormField k) ^ 2 ≤
      ENNReal.ofReal (Real.sqrt 3) * hg.tensorLp b₀ 2 univ (hg.ricciJetTensor 0) := by
  have hfour : hg.scalarLp b₀ 2 univ (Initial.normSq hg k) =
      hg.tensorLp b₀ 4 univ (Tensor.ofFormField k) ^ 2 := by
    rw [tensorLp,scalarLp_univ,scalarLp_univ]
    exact Introduction.fourth_power_eLpNorm (hg.spatialVolume b₀)
      (fun p => hg.tensorNorm (Tensor.ofFormField k p))
  refine ⟨hfour,?_⟩
  rw [← hfour,tensorLp,scalarLp_univ,scalarLp_univ]
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
  apply Eventually.of_forall
  intro p
  rw [← he p]
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [mul_pow,Real.sq_sqrt (by norm_num),Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  exact hg.scalar_sq_le_ricci p

end IsRiemannian

theorem MaximalData.scalar_bound (D : MaximalData) :
    D.metric.tensorLp b₀ 4 univ (Tensor.ofFormField D.k) ^ 2 ≤
      ENNReal.ofReal (Real.sqrt 3) * D.P 0 := by
  have h := (D.metric.scalar_bound (k := D.k) (fun p => (D.constraints p).2.2)).2
  rw [D.metric.tensorLp_two_eq_tensorL2 (D.metric.regular_ricciJetTensor
    (chartExtensions_of_smooth contMDiff_id) Initial.basis 0)] at h
  rw [D.P_zero]
  exact h.trans (mul_le_mul_right le_self_add _)

end Curvature

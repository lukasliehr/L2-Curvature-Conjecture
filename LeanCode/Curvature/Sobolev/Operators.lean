import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Completions, extension from a core and operator norm inversion

All assertions include the zero space. In particular the Neumann estimate
uses the upper bound on the identity norm without assuming equality.
-/

open Filter UniformSpace
open scoped Ring Topology

namespace Curvature.Sobolev

section Extension
variable {𝕜 N X Y : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup N] [NormedSpace 𝕜 N]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]

/-- `st:fourier:background-completion` (a), for the canonical Banach completion. -/
theorem completion_dense :
    DenseRange (Completion.toComplₗᵢ : N →ₗᵢ[𝕜] Completion N) :=
  Completion.denseRange_coe

/-- `st:fourier:background-completion` (b) along a dense linear isometry.
Uniqueness uses agreement on the core alone. -/
theorem extension_of_dense_isometry (e : N →ₗᵢ[𝕜] X) (he : DenseRange e)
    (T : N →L[𝕜] Y) :
    ∃ U : X →L[𝕜] Y, (∀ n, U (e n) = T n) ∧ ‖U‖ = ‖T‖ ∧
      ∀ S : X →L[𝕜] Y, (∀ n, S (e n) = T n) → S = U := by
  let U := T.toLinearMap.extendOfNorm e.toLinearMap
  have hb : ∀ n, ‖T.toLinearMap n‖ ≤ ‖T‖ * ‖e.toLinearMap n‖ := by
    intro n
    change ‖T n‖ ≤ ‖T‖ * ‖e n‖
    rw [e.norm_map]
    exact T.le_opNorm n
  have hd : DenseRange e.toLinearMap := he
  have hug : ∀ n, U (e n) = T n := LinearMap.extendOfNorm_eq hd ⟨‖T‖, hb⟩
  refine ⟨U, hug, le_antisymm ?_ ?_, ?_⟩
  · exact LinearMap.opNorm_extendOfNorm_le hd (norm_nonneg T) hb
  · refine T.opNorm_le_bound (norm_nonneg U) fun n ↦ ?_
    rw [← hug n, ← e.norm_map n]
    exact U.le_opNorm _
  · intro S hS
    exact (LinearMap.extendOfNorm_unique hd ‖T‖ hb S (LinearMap.ext hS)).symm

/-- The subspace formulation with the inherited operator norm. -/
theorem extension_of_dense_submodule (D : Submodule 𝕜 X) (hD : Dense (D : Set X))
    (T : D →L[𝕜] Y) :
    ∃ U : X →L[𝕜] Y, (∀ n : D, U n = T n) ∧ ‖U‖ = ‖T‖ ∧
      ∀ S : X →L[𝕜] Y, (∀ n : D, S n = T n) → S = U := by
  have hd : DenseRange D.subtypeₗᵢ := by
    change DenseRange (Subtype.val : D → X)
    simpa [DenseRange] using hD
  exact extension_of_dense_isometry D.subtypeₗᵢ hd T

/-- Every bounded operator on the core has a unique operator on the completion. -/
theorem extension_to_completion (T : N →L[𝕜] Y) :
    ∃ U : Completion N →L[𝕜] Y, (∀ n : N, U n = T n) ∧ ‖U‖ = ‖T‖ ∧
      ∀ S : Completion N →L[𝕜] Y, (∀ n : N, S n = T n) → S = U :=
  extension_of_dense_isometry (𝕜 := 𝕜) (N := N) (X := Completion N) (Y := Y)
    Completion.toComplₗᵢ (completion_dense (𝕜 := 𝕜) (N := N)) T

end Extension

/-- The first-slot-linear pairing is preserved on the Hilbert completion. -/
theorem completion_inner {𝕜 N : Type*} [RCLike 𝕜] [NormedAddCommGroup N]
    [InnerProductSpace 𝕜 N] (u v : N) :
    inner 𝕜 (v : Completion N) (u : Completion N) = inner 𝕜 v u :=
  Completion.inner_coe v u

/-- `sc:operator:neumann` (`part02.tex:6244–6272`).
The sums through index `N` converge in operator norm to the two-sided inverse. -/
theorem neumann {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (T : E →L[𝕜] E) (hT : ‖T‖ < 1) :
    HasSum (fun n : ℕ ↦ (-T) ^ n) (1 + T)⁻¹ʳ ∧
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1), (-T) ^ n)
      atTop (𝓝 (1 + T)⁻¹ʳ) ∧
    (1 + T) * (1 + T)⁻¹ʳ = 1 ∧ (1 + T)⁻¹ʳ * (1 + T) = 1 ∧
    ‖(1 + T)⁻¹ʳ‖ ≤ (1 - ‖T‖)⁻¹ := by
  have h : ‖-T‖ < 1 := by rwa [norm_neg]
  have hu : IsUnit (1 + T) := by
    simpa only [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one h
  have hs : HasSum (fun n : ℕ ↦ (-T) ^ n) (1 + T)⁻¹ʳ := by
    simpa only [sub_neg_eq_add] using hasSum_geom_series_inverse (-T) h
  refine ⟨hs, hs.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1),
    Ring.mul_inverse_cancel _ hu, Ring.inverse_mul_cancel _ hu, ?_⟩
  have hb := tsum_geometric_le_of_norm_lt_one (-T) h
  rw [hs.tsum_eq, norm_neg] at hb
  have hi : ‖(1 : E →L[𝕜] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  exact hb.trans (add_le_of_nonpos_left (sub_nonpos.mpr hi))

end Curvature.Sobolev

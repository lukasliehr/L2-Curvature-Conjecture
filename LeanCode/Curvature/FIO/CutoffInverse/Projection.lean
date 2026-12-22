import Curvature.Analysis.Operator
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-!
# Surjectivity from a square-summable deviation from the identity

The finite cutoff step of `sc:fio:actual-inverse`. A bounded-below
operator has closed iterated ranges. If the first range is proper,
the normalized differences of successive orthogonal projections
give arbitrarily long orthonormal families, each contributing at
least one per vector to the squared deviation.
-/

open Filter MeasureTheory Set
open scoped NNReal InnerProductSpace Topology
noncomputable section

namespace Curvature.FIO.CutoffInverse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem unit_difference {U V : Submodule ℂ E} (hv : IsClosed (V : Set E)) (hlt : V < U) :
    ∃ x ∈ U, x ∈ Vᗮ ∧ ‖x‖ = 1 := by
  obtain ⟨y,hy,hy'⟩ := Set.not_subset_iff_exists_mem_notMem.mp
    (show ¬(U : Set E) ⊆ V from hlt.not_ge)
  letI : CompleteSpace V := hv.completeSpace_coe
  let z := y - V.starProjection y
  have hz : z ≠ 0 := fun h => hy' ((sub_eq_zero.mp h).symm ▸ V.starProjection_apply_mem y)
  have hu : z ∈ U := U.sub_mem hy (hlt.le (V.starProjection_apply_mem y))
  have ho : z ∈ Vᗮ := Submodule.sub_starProjection_mem_orthogonal y
  let c : ℂ := (↑‖z‖ : ℂ)⁻¹
  refine ⟨c • z,U.smul_mem c hu,Vᗮ.smul_mem c ho,?_⟩
  rw [norm_smul,show c = _ from rfl,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

theorem obstruction (T : E →L[ℂ] E) (hc : Topology.IsClosedEmbedding T)
    (hn : ¬ Function.Surjective T) :
    ∃ u : ℕ → E, Orthonormal ℂ u ∧ ∀ j, 1 ≤ ‖T (u j) - u j‖^2 := by
  let V : ℕ → Submodule ℂ E := fun n => T.toLinearMap.iterateRange n
  have step (n : ℕ) : V (n+1) = (V n).map T.toLinearMap := LinearMap.iterateRange_succ
  have zero : V 0 = ⊤ := by simp [V,Module.End.one_eq_id]
  have closed (n) : IsClosed (V n : Set E) := by
    induction n with
    | zero => rw [zero]; exact isClosed_univ
    | succ n ih =>
      rw [step]
      exact hc.isClosedMap _ ih
  have down (n) : V (n+1) < V n := by
    induction n with
    | zero =>
      rw [step,zero,Submodule.map_top]
      exact lt_top_iff_ne_top.mpr (fun h => hn (LinearMap.range_eq_top.mp h))
    | succ n ih =>
      rw [step (n+1),step n]
      rw [step n] at ih
      exact Submodule.map_strictMono_of_injective (f := T.toLinearMap) hc.injective ih
  have hv := (strictAnti_nat_of_succ_lt down).antitone
  choose u hu ho hnorm using fun n => unit_difference (closed (n+1)) (down n)
  have hp {i j : ℕ} (h : i < j) : ⟪u j,u i⟫_ℂ = 0 := ho i _ (hv h (hu j))
  refine ⟨u,⟨hnorm,?_⟩,?_⟩
  · intro i j hij
    rcases lt_or_gt_of_ne hij with h|h
    · exact inner_eq_zero_symm.mp (hp h)
    exact hp h
  · intro j
    have hm : T (u j) ∈ V (j+1) := by
      rw [step]
      exact ⟨u j,hu j,rfl⟩
    have hh : ⟪T (u j),u j⟫_ℂ = 0 := ho j _ hm
    rw [norm_sub_sq (𝕜 := ℂ),hh,hnorm]
    simp

theorem onto (T : E →L[ℂ] E) {c : ℝ} (hc : 0 < c) (hl : ∀ x, c*‖x‖ ≤ ‖T x‖)
    {A : ℝ} (hs : ∀ (u : ℕ → E), Orthonormal ℂ u →
      ∀ m, (∑ j ∈ Finset.range m, ‖T (u j) - u j‖^2) ≤ A) : Function.Surjective T := by
  have ha : AntilipschitzWith (⟨c⁻¹,inv_nonneg.mpr hc.le⟩ : ℝ≥0) T := by
    apply AddMonoidHomClass.antilipschitz_of_bound
    intro x
    change ‖x‖ ≤ c⁻¹ * ‖T x‖
    rw [← div_eq_inv_mul,le_div_iff₀' hc]
    exact hl x
  by_contra hn
  obtain ⟨u,hu,h⟩ := obstruction T (ha.isClosedEmbedding T.uniformContinuous) hn
  obtain ⟨m,hm⟩ := exists_nat_gt A
  exact hm.not_ge ((show (m:ℝ) ≤ ∑ j ∈ Finset.range m, ‖T (u j) - u j‖^2 from
    by simpa using Finset.sum_le_sum (s := Finset.range m) (fun i _ => h i)).trans (hs u hu m))

end Curvature.FIO.CutoffInverse

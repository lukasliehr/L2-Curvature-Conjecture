import Curvature.Einstein.State.Graph.Paths

/-!
# The multi-index size of a state curve

For `st:fd029-3:state`, every multi-index occurs exactly once in
the numerical square sum. At order m the ratio between the Fourier
and multi-index norms is bounded by 2ᵐ. Forgetting higher slots is
contractive for the multi-index norm itself.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Einstein.Iteration.Curve
open Sobolev (axis MultiIndex Hs L2Class indices)
open Weighted (JetIndex MemSobolev)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {I : Set ℝ} {k : ℕ∞} {u : Field V} {t : ℝ} (h : Curve I k u)

include h

theorem size_sq_classical (m : ℕ) (ht : t ∈ I) :
    size m (u t) ^ 2 =
      ∑ α ∈ indices 3 m, (eLpNorm (jets α u t) 2 volume).toReal ^ 2 := by
  have hc : ContDiffOn ℝ m (u t) (⊤ : Weighted.Region) :=
    ((h.smooth ht).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)).contDiffOn
  have he := (weak_jets hc).2.2.2
  simp only [Weighted.vol,TopologicalSpace.Opens.coe_top,Measure.restrict_univ,← Mixed.derivs_axis] at he
  rw [size,← ENNReal.toReal_pow,he,
    ENNReal.toReal_sum (fun α _ => ENNReal.pow_ne_top (h.memLp_jet α.val ht).2.ne),
    ← Finset.sum_coe_sort (indices 3 m)]
  exact Finset.sum_congr rfl fun _ _ => ENNReal.toReal_pow _ _

theorem size_sq (m : ℕ) (ht : t ∈ I) :
    size m (u t) ^ 2 = ∑ α ∈ indices 3 m, ‖Graph.part m α (h.atOrder m t)‖ ^ 2 := by
  rw [h.size_sq_classical m ht]
  refine Finset.sum_congr rfl fun α ha => ?_
  rw [Lp.norm_def,eLpNorm_congr_ae (h.jet_represents m ha ht)]

theorem size_comparison (m : ℕ) (ht : t ∈ I) :
    size m (u t) ≤ ‖h.atOrder m t‖ ∧ ‖h.atOrder m t‖ ≤ 2^m * size m (u t) := by
  obtain ⟨v,hv,h₁,h₂⟩ := (h.memSobolev m ht).exists_realSpace
  rw [h.unique m ht v hv] at h₁ h₂
  refine ⟨le_of_sq_le_sq h₁ (norm_nonneg _),le_of_sq_le_sq ?_ (by unfold size; positivity)⟩
  rw [mul_pow,← pow_mul,mul_comm m 2,pow_mul,show (2:ℝ)^2 = 4 by norm_num]
  exact h₂

theorem size_mono {m n : ℕ} (hmn : m ≤ n) (ht : t ∈ I) : size m (u t) ≤ size n (u t) := by
  apply le_of_sq_le_sq _ (show 0 ≤ size n (u t) from ENNReal.toReal_nonneg)
  rw [h.size_sq_classical m ht,h.size_sq_classical n ht]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact fun _ ha => Sobolev.mem_indices.mpr ((Sobolev.mem_indices.mp ha).trans hmn)
  · exact fun _ _ _ => sq_nonneg _

theorem size_continuous (m : ℕ) : ContinuousOn (fun t => size m (u t)) I := by
  have hc : ContinuousOn (fun t => ∑ α ∈ indices 3 m, ‖Graph.part m α (h.atOrder m t)‖ ^ 2) I :=
    continuousOn_finsetSum _ fun α _ => ((Graph.part m α).continuous.comp_continuousOn
      (h.regular m).continuousOn).norm.pow 2
  exact hc.sqrt.congr fun t ht => by dsimp only; rw [← h.size_sq m ht,Real.sqrt_sq (by unfold size; positivity)]

end Curvature.Einstein.Iteration.Curve

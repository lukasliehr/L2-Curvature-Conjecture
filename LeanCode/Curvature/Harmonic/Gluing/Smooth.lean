import Curvature.Harmonic.Gluing.Basic

/-!
# Smooth normalized tests for the glued coordinate map

For `st:fd019-3:gluing`, the denominator is positive wherever it is
evaluated. The numerator restricts each test to the original compact
support. Their limit extensions reproduce the identity on the full
closed ball where the prescribed sum of cutoffs is at least one.
-/

open Filter Metric Set Manifold IsManifold Finset
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Harmonic.EuclideanData

open Approximation
local notation "I" => 𝓘(ℝ, X)
universe u v

variable {M : ℕ → Type u} [∀ j, TopologicalSpace (M j)] [∀ j, ChartedSpace X (M j)]
    [∀ j, IsManifold I ∞ (M j)] {g : ∀ j, BilinearField I (M j)}
    {hg : ∀ j, IsRiemannian I (g j)} {p : ∀ j, M j} {ε s : ℝ} {A : Type v} [Fintype A]
    (D : EuclideanData hg p ε 1 s A)

theorem density_smooth : ContDiff ℝ ∞ D.density :=
  ContDiff.sum fun b _ => extend_contDiff (D.regular b) (D.inverse b)
    (D.small_source b) D.smooth D.compact D.support

theorem density_nonneg (y : X) : 0 ≤ D.density y := by
  apply sum_nonneg
  intro b _
  by_cases hy : y ∈ (D.h b).symm.symm '' ball 0 s
  · rw [extend_of_mem hy]
    exact (D.range _).1
  · rw [extend_of_notMem hy]

theorem theta_pos {t : ℝ} (ht : 0 ≤ t) : 0 < theta t := by
  rcases ht.eq_or_lt with rfl | ht'
  · simp [theta]
  · unfold theta
    linarith [Real.smoothTransition.le_one t]

theorem theta_eq {t : ℝ} (ht : 1 ≤ t) : theta t = t := by
  rw [theta,Real.smoothTransition.one_of_one_le ht,add_sub_cancel_right]

theorem theta_smooth : ContDiff ℝ ∞ theta :=
  (contDiff_id.add contDiff_const).sub Real.smoothTransition.contDiff

theorem chartTest_subset (b : A) : tsupport (D.chartTest b) ⊆ tsupport D.ψ := by
  apply closure_minimal _ (isClosed_tsupport _)
  exact Function.support_subset_iff'.mpr fun _ hx => by
    rw [chartTest,image_eq_zero_of_notMem_tsupport hx,zero_div,zero_smul]

theorem chartTest_support (b : A) : tsupport (D.chartTest b) ⊆ ball 0 s :=
  (D.chartTest_subset b).trans D.support

theorem chartTest_compact (b : A) : HasCompactSupport (D.chartTest b) :=
  IsCompact.of_isClosed_subset D.compact (isClosed_tsupport _) (D.chartTest_subset b)

theorem chartTest_smooth (b : A) : ContDiff ℝ ∞ (D.chartTest b) := by
  apply contMDiff_iff_contDiff.mp
  refine contMDiff_of_tsupport fun x hx => ?_
  have hm := D.small_source b (D.chartTest_support b hx)
  have hh := (D.regular b).contDiffAt ((D.h b).open_source.mem_nhds hm)
  have hd := (theta_smooth.comp D.density_smooth).contDiffAt.comp x hh
  exact ((D.smooth.contDiffAt.div hd (theta_pos (D.density_nonneg _)).ne').smul hh).contMDiffAt

theorem chartTest_limit (b : A) (y : X) :
    extend (D.h b).symm s (D.chartTest b) y =
      (extend (D.h b).symm s D.ψ y / theta (D.density y)) • y := by
  by_cases hy : y ∈ (D.h b).symm.symm '' ball 0 s
  · rw [extend_of_mem hy,extend_of_mem hy,chartTest]
    have hm : y ∈ (D.h b).target := by
      obtain ⟨z,hz,rfl⟩ := hy
      exact (D.h b).map_source (D.small_source b hz)
    rw [(D.h b).right_inv hm]
  · rw [extend_of_notMem hy,extend_of_notMem hy,zero_div,zero_smul]

theorem sum_limit {y : X} (hy : y ∈ Metric.closedBall (0:X) 10) :
    (∑ b, extend (D.h b).symm s (D.chartTest b) y) = y := by
  have hd : 1 ≤ D.density y := D.limit_cover y (by simpa only [mul_one] using hy)
  simp_rw [D.chartTest_limit]
  rw [← Finset.sum_smul,← Finset.sum_div,theta_eq hd]
  change (D.density y / D.density y) • y = y
  rw [div_self (zero_lt_one.trans_le hd).ne',one_smul]

variable [∀ j, T2Space (M j)]

theorem raw_smooth (n : ℕ) : ContMDiff I I ∞ (D.raw n) :=
  ContMDiff.sum fun b _ => extend_contMDiff (D.atlas b n) (D.small_target b n)
    (D.chartTest_smooth b) (D.chartTest_compact b) (D.chartTest_support b)

theorem glued_smooth (n : ℕ) : ContMDiff I I ∞ (D.glued n) :=
  (D.raw_smooth n).sub contMDiff_const

theorem raw_local_smooth (a : A) (n : ℕ) :
    ContDiffOn ℝ ∞ (D.raw n ∘ (D.χ a n).symm) (ball 0 (2*s)) := by
  rw [← D.target a n]
  exact ((D.raw_smooth n).comp_contMDiffOn
    (contMDiffOn_symm_of_mem_maximalAtlas (D.atlas a n))).contDiffOn

theorem localMap_smooth (a : A) (n : ℕ) :
    ContDiffOn ℝ ∞ (D.localMap a n) (ball 0 (2*s)) := by
  rw [← D.target a n]
  exact ((D.glued_smooth n).comp_contMDiffOn
    (contMDiffOn_symm_of_mem_maximalAtlas (D.atlas a n))).contDiffOn

end Curvature.Harmonic.EuclideanData

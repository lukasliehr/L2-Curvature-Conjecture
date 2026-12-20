import Curvature.Extension.Radial.Homogeneous
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-! # Local integrability of a smooth homogeneous kernel with positive gain -/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace Curvature.Extension.Radial

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem measurable_off_zero {K : X → V} (hc : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ K x) :
    AEStronglyMeasurable K volume := by
  have H : ContinuousOn K ({0}ᶜ : Set X) :=
    fun x hx => (hc x hx).continuousAt.continuousWithinAt
  have he : (volume : Measure X).restrict {0}ᶜ = volume :=
    Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; simp)
  have h := H.aestronglyMeasurable (μ := volume) (measurableSet_singleton _).compl
  rwa [he] at h

theorem homogeneous_size {d : ℕ} {K : X → V} (hK : Homogeneous ((d : ℤ) - 3) K)
    (h0 : K 0 = 0) (hc : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ K x) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x, ‖K x‖ ≤ C * ‖x‖ ^ (-(3 - (d : ℝ))) := by
  obtain ⟨C, hC, h⟩ := hK.derivative_bound hc 0
  refine ⟨C, hC, ?_⟩
  intro x
  by_cases hx : x = 0
  · rw [hx, h0, norm_zero]
    exact mul_nonneg (zero_le_one.trans hC) (Real.rpow_nonneg (norm_nonneg _) _)
  have h' := h x hx
  rw [norm_iteratedFDeriv_zero, Nat.cast_zero, sub_zero, ← Real.rpow_intCast] at h'
  push_cast at h'
  rwa [neg_sub]

theorem homogeneous_integrableOn_ball {d : ℕ} {K : X → V} (hd : d = 1 ∨ d = 2)
    (hK : Homogeneous ((d : ℤ) - 3) K) (h0 : K 0 = 0)
    (hc : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ K x) (A : ℝ) :
    IntegrableOn K (Metric.ball 0 A) := by
  obtain ⟨C, _, h⟩ := homogeneous_size hK h0 hc
  have hdim : Module.finrank ℝ X = 3 := by simp [X, Weighted.X, Sobolev.Domain]
  apply integrableOn_ball_of_norm_le_rpow (by rw [hdim]; norm_num)
    (C := C) (α := 3 - (d : ℝ)) _ (Eventually.of_forall h) (measurable_off_zero hc)
  rcases hd with rfl | rfl <;> norm_num [hdim]

theorem homogeneous_locallyIntegrable {d : ℕ} {K : X → V} (hd : d = 1 ∨ d = 2)
    (hK : Homogeneous ((d : ℤ) - 3) K) (h0 : K 0 = 0)
    (hc : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ K x) :
    LocallyIntegrable K volume := by
  rw [locallyIntegrable_iff]
  intro s hs
  obtain ⟨r, _, h⟩ := hs.isBounded.exists_pos_norm_lt
  exact (homogeneous_integrableOn_ball hd hK h0 hc r).mono_set
    (fun x hx => mem_ball_zero_iff.mpr (h x hx))

end Curvature.Extension.Radial

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Real interval calculus

`st:xb-012:interval-calculus`. For an arbitrary pair of endpoints
only the unordered closed interval has to lie in the open set.
The mean-value witness is asserted for strictly increasing endpoints.
-/

open Filter MeasureTheory Set
open scoped Interval Topology

namespace Curvature.Elliptic.LocalBackground

theorem primitive {h : ℝ → ℝ} (hh : Continuous h) (c : ℝ) :
    ContDiff ℝ 1 (fun s => ∫ t in c..s, h t) ∧
    ∀ s, HasDerivAt (fun u => ∫ t in c..u, h t) (h s) s := by
  have hd (s : ℝ) := intervalIntegral.integral_hasDerivAt_right
    (hh.intervalIntegrable c s) (hh.stronglyMeasurableAtFilter _ _) hh.continuousAt
  exact ⟨contDiff_one_iff_deriv.mpr ⟨fun s => (hd s).differentiableAt,
    hh.congr fun s => (hd s).deriv.symm⟩,hd⟩

theorem interval_calculus {v : ℝ → ℝ} {a b : ℝ} {U : Set ℝ}
    (ho : IsOpen U) (hv : ContDiffOn ℝ 1 v U) (hi : uIcc a b ⊆ U) :
    IntervalIntegrable (deriv v) volume a b ∧ (∫ t in a..b, deriv v t) = v b - v a ∧
    (a < b → ∃ z ∈ Ioo a b, v b - v a = (b-a) * deriv v z) ∧
    ∀ L : ℝ, 0 ≤ L → (∀ t ∈ uIcc a b, |deriv v t| ≤ L) → |v b - v a| ≤ L * |b-a| := by
  have hd : ∀ t ∈ uIcc a b, DifferentiableAt ℝ v t := fun _ ht =>
    (hv.contDiffAt (ho.mem_nhds (hi ht))).differentiableAt one_ne_zero
  have hm := ((hv.continuousOn_deriv_of_isOpen ho le_rfl).mono hi).intervalIntegrable
    (μ := volume)
  refine ⟨hm,intervalIntegral.integral_deriv_eq_sub hd hm,?_,?_⟩
  · intro hab
    rw [uIcc_of_le hab.le] at hi
    obtain ⟨z,hz,he⟩ := exists_deriv_eq_slope v hab (hv.continuousOn.mono hi)
      ((hv.differentiableOn one_ne_zero).mono (Ioo_subset_Icc_self.trans hi))
    exact ⟨z,hz,by rw [he,mul_div_cancel₀ _ (sub_pos.mpr hab).ne']⟩
  · intro L _ hL
    simpa only [Real.norm_eq_abs] using
      (convex_uIcc (𝕜 := ℝ) a b).norm_image_sub_le_of_norm_deriv_le hd
        (fun t ht => by rw [Real.norm_eq_abs]; exact hL t ht) (by simp) (by simp)

/-- The compact derivative supremum used in `st:green:background` (3). -/
theorem lipschitz_on_compact_interval {h : ℝ → ℝ} {a b : ℝ} {U : Set ℝ}
    (hab : a ≤ b) (ho : IsOpen U) (hh : ContDiffOn ℝ 1 h U) (hi : Icc a b ⊆ U) :
    ∃ z ∈ Icc a b, (∀ t ∈ Icc a b, |deriv h t| ≤ |deriv h z|) ∧
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |h t - h s| ≤ |deriv h z| * |t-s| := by
  obtain ⟨z,hz,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab)
    ((hh.continuousOn_deriv_of_isOpen ho le_rfl).abs.mono hi)
  refine ⟨z,hz,fun _ ht => hmax ht,fun s hs t ht => ?_⟩
  have hsub := ordConnected_Icc.uIcc_subset hs ht
  exact (interval_calculus ho hh (hsub.trans hi)).2.2.2 _ (abs_nonneg _)
    (fun _ hx => hmax (hsub hx))

end Curvature.Elliptic.LocalBackground

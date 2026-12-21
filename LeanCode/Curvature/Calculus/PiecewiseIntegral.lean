import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integrating the derivative of a piecewise smooth curve

`st:fm181-2:piecewise-integral`. The two within derivatives of a curve
can differ at a junction. The derivative used for integration is set
to zero at every cut, including the two endpoints.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Piecewise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : ℝ} {w : ℝ → E} {t : ℕ → ℝ} {N : ℕ}

def derivative (w : ℝ → E) (t : ℕ → ℝ) (N : ℕ) (s : ℝ) : E :=
  if s ∈ (Finset.range (N+1)).image t then 0 else deriv w s

theorem derivative_cut {i : ℕ} (hi : i ≤ N) : derivative w t N (t i) = 0 :=
  if_pos (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))

theorem derivative_ae : derivative w t N =ᵐ[volume] deriv w := by
  let C := (Finset.range (N+1)).image t
  have he : ∀ᵐ s ∂volume, s ∉ C := by
    rw [ae_iff]
    simpa using C.finite_toSet.countable.measure_zero volume
  filter_upwards [he] with s hs using if_neg hs

variable [CompleteSpace E]

private theorem single (h : u < v) (hw : ContDiffOn ℝ 1 w (Icc u v)) :
    IntervalIntegrable (deriv w) volume u v ∧ (∫ s in u..v, deriv w s) = w v - w u := by
  have hi : IntervalIntegrable (deriv w) volume u v := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le h.le,IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    have hc := hw.continuousOn_derivWithin (uniqueDiffOn_Icc h) le_rfl
    exact ((hc.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self).congr_fun
      (fun s hs => derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)) measurableSet_Ioo
  refine ⟨hi,intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le h.le hw.continuousOn
    (fun s hs => ?_) hi⟩
  exact ((hw.differentiableOn one_ne_zero).differentiableAt
    (Icc_mem_nhds hs.1 hs.2)).hasDerivAt.hasDerivWithinAt

private theorem pieces (ht : ∀ i < N, t i < t (i+1))
    (hw : ∀ i < N, ContDiffOn ℝ 1 w (Icc (t i) (t (i+1)))) :
    t 0 ≤ t N ∧ IntervalIntegrable (deriv w) volume (t 0) (t N) ∧
      (∫ s in t 0..t N, deriv w s) = w (t N) - w (t 0) := by
  induction N with
  | zero => simp
  | succ n ih =>
    obtain ⟨h₀,h₁,h₂⟩ := ih (fun i hi => ht i (Nat.lt_succ_of_lt hi))
      (fun i hi => hw i (Nat.lt_succ_of_lt hi))
    have h := ht n (Nat.lt_succ_self n)
    obtain ⟨hi,he⟩ := single h (hw n (Nat.lt_succ_self n))
    refine ⟨h₀.trans h.le,h₁.trans hi,?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals h₁ hi,h₂,he]
    abel

theorem piecewise_integral (h₀ : t 0 = u) (hN : t N = v) (ht : ∀ i < N, t i < t (i+1))
    (hw : ∀ i < N, ContDiffOn ℝ 1 w (Icc (t i) (t (i+1)))) :
    IntegrableOn (derivative w t N) (Icc u v) ∧
    w v - w u = (∫ s in u..v, derivative w t N s) ∧
    ‖w v - w u‖ ≤ ∫ s in u..v, ‖derivative w t N s‖ := by
  obtain ⟨h,hi,he⟩ := pieces ht hw
  rw [h₀,hN] at h hi he
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le h] at hi
  rw [intervalIntegral.integral_of_le h,← integral_Icc_eq_integral_Ioc] at he
  have ha : derivative w t N =ᵐ[volume.restrict (Icc u v)] deriv w := ae_restrict_of_ae (s := Icc u v) (derivative_ae (w := w) (t := t) (N := N))
  rw [intervalIntegral.integral_of_le h,intervalIntegral.integral_of_le h,
    ← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc,← he,← integral_congr_ae ha]
  exact ⟨hi.congr ha.symm,rfl,norm_integral_le_integral_norm _⟩

end Curvature.Piecewise

import Curvature.Fourier.TimeSlices.Constant

/-!
# The Banach-valued indefinite integral

Use a triangular Fubini identity for the weak derivative. Integrability
is needed only on the open interval and the primitive is evaluated up
to both endpoints, with oriented increments in either order.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Fourier.TimeSlices
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false


variable {a b s t : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {g : ℝ → E}

def primitive (a : ℝ) (g : ℝ → E) (t : ℝ) := ∫ s in a..t, g s

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem interval_integrable (hg : Integrable g (length a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) : IntervalIntegrable g volume s t := by
  have hh : IntegrableOn g (Icc a b) := by
    rw [IntegrableOn,← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact hg
  exact intervalIntegrable_iff.mpr
    (hh.mono_set (uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht)))

theorem primitive_weak (hg : Integrable g (length a b)) : WeakTime a b (primitive a g) g := by
  intro φ
  have hc : Continuous (deriv φ) := φ.contDiff.continuous_deriv (by simp)
  have hi : Integrable (deriv φ) (length a b) :=
    (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hh := triangle (a := a) (b := b) (f := fun t s => deriv φ t • g s)
    (integrable_pair (ContinuousLinearMap.lsmul ℝ ℝ) hi hg)
  have he (r : ℝ) : (∫ t in r..b, deriv φ t • g r) = -(φ r • g r) := by
    have hz : φ b = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => (lt_irrefl b) (φ.tsupport_subset h).2)
    rw [intervalIntegral.integral_smul_const,intervalIntegral.integral_deriv_eq_sub
      (fun x _ => φ.contDiff.differentiable (by simp) x) (hc.intervalIntegrable _ _),
      hz,zero_sub,neg_smul]
  simp_rw [intervalIntegral.integral_smul,he] at hh
  rw [integral_neg] at hh
  exact hh

end Curvature.Fourier.TimeSlices

import Curvature.Fourier.TimeSlices.Triangle
import Curvature.Elliptic.LocalBackground.Interval

/-!
# Real time tests and zero-mean primitives

A zero integral puts the primitive back into the same test space.
Both endpoints are kept away from the support, with no restriction
on whether the original test is zero.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Fourier.TimeSlices
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false


variable {a b : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The time identity for unbundled Bochner representatives. -/
def WeakTime (a b : ℝ) (f g : ℝ → E) : Prop :=
  ∀ φ : 𝓓(window a b,ℝ), (∫ t, deriv φ t • f t ∂length a b) =
    -(∫ t, φ t • g t ∂length a b)

theorem testD_time (φ : 𝓓(window a b,ℝ)) (x : ℝ) :
    Sobolev.testD [1] φ x = deriv φ x := by
  rw [Sobolev.testD_cons,Sobolev.testD_nil]
  rfl

theorem primitive_test (hab : a < b) (φ : 𝓓(window a b,ℝ))
    (hφ : (∫ t, φ t ∂length a b) = 0) :
    ∃ ψ : 𝓓(window a b,ℝ), deriv ψ = φ := by
  obtain ⟨z,hz⟩ := nonempty_Ioo.mpr hab
  let K := insert z (tsupport φ)
  have hk : IsCompact K := φ.hasCompactSupport.insert z
  have hh : K ⊆ Ioo a b := insert_subset hz φ.tsupport_subset
  obtain ⟨l,hl⟩ := hk.exists_isLeast (insert_nonempty _ _)
  obtain ⟨r,hr⟩ := hk.exists_isGreatest (insert_nonempty _ _)
  let F (t : ℝ) := ∫ s in a..t, φ s
  have hs : tsupport F ⊆ Icc l r := by
    refine closure_minimal ?_ isClosed_Icc
    intro x hx
    by_contra hn
    rcases not_and_or.mp hn with h|h
    · have h₀ : EqOn φ (fun _ => 0) (uIcc a x) := by
        intro y hy
        refine image_eq_zero_of_notMem_tsupport ?_
        intro hy'
        have hu : y < l := hy.2.trans_lt (max_lt (hh hl.1).1 (lt_of_not_ge h))
        exact hu.not_ge (hl.2 (mem_insert_of_mem _ hy'))
      exact hx ((intervalIntegral.integral_congr h₀).trans (by simp))
    · have h₀ : EqOn φ (fun _ => 0) (uIcc x b) := by
        intro y hy
        refine image_eq_zero_of_notMem_tsupport ?_
        intro hy'
        have hu : r < y := (lt_min (lt_of_not_ge h) (hh hr.1).2).trans_le hy.1
        exact hu.not_ge (hr.2 (mem_insert_of_mem _ hy'))
      have he := intervalIntegral.integral_add_adjacent_intervals
        (φ.continuous.intervalIntegrable a x (μ := volume))
        (φ.continuous.intervalIntegrable x b)
      rw [intervalIntegral.integral_congr h₀,interval_eq hab.le,hφ] at he
      exact hx (by simpa using he)
  have hd := (Elliptic.LocalBackground.primitive φ.continuous a).2
  have he : deriv F = φ := funext fun _ => (hd _).deriv
  have hf : ContDiff ℝ ∞ F :=
    contDiff_infty_iff_deriv.mpr ⟨fun _ => (hd _).differentiableAt,he.symm ▸ φ.contDiff⟩
  exact ⟨⟨F,hf,isCompact_Icc.of_isClosed_subset (isClosed_tsupport F) hs,
    hs.trans (Icc_subset_Ioo (hh hl.1).1 (hh hr.1).2)⟩,he⟩

theorem unit_test (hab : a < b) : ∃ φ : 𝓓(window a b,ℝ), (∫ t, φ t ∂length a b) = 1 := by
  have hn : ∃ φ : 𝓓(window a b,ℝ), (∫ t, φ t ∂length a b) ≠ 0 := by
    by_contra! h
    have hh : (fun _ => (1:ℝ)) =ᵐ[length a b] 0 := by
      refine Sobolev.test_separation (Ω := window a b) (continuousOn_const.locallyIntegrableOn (window a b).isOpen.measurableSet) ?_
      intro φ
      simpa only [smul_eq_mul,mul_one] using! h φ
    obtain ⟨x,hx⟩ := nonempty_Ioo.mpr hab
    exact one_ne_zero (Measure.eqOn_open_of_ae_eq hh isOpen_Ioo continuousOn_const
      continuousOn_const hx)
  obtain ⟨φ,hφ⟩ := hn
  refine ⟨(∫ t, φ t ∂length a b)⁻¹ • φ,?_⟩
  change (∫ t, (∫ s, φ s ∂length a b)⁻¹ • φ t ∂length a b) = 1
  rw [integral_smul,smul_eq_mul,inv_mul_cancel₀ hφ]

end Curvature.Fourier.TimeSlices

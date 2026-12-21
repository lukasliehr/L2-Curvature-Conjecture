import Curvature.Analysis.IntervalSubstitution
import Curvature.Measure.Completion

/-!
# Monotone substitution and null preimages

Remark 109.1(O4) (`st:homrestart:oriented-atoms:background`). The
strict derivative sign follows from monotonicity and the positive lower
bound on its absolute value. The statement includes the singleton.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Atoms

variable {a b c : ℝ} {u d : ℝ → ℝ}
    (hm : StrictMonoOn u (Icc a b) ∨ StrictAntiOn u (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt u (d t) t)
    (hc : 0 < c) (hl : ∀ t ∈ Ioo a b, c ≤ |d t|)

include hm hd hc hl in
theorem derivative_sign :
    (∀ t ∈ Ioo a b, 0 < d t) ∨ ∀ t ∈ Ioo a b, d t < 0 := by
  rcases hm with hm|hm
  · left
    intro t ht
    have h := hm.monotoneOn.derivWithin_nonneg (x := t)
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2),(hd t ht).deriv] at h
    exact h.lt_of_ne (abs_pos.mp (hc.trans_le (hl t ht))).symm
  · right
    intro t ht
    have h := hm.antitoneOn.derivWithin_nonpos (x := t)
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2),(hd t ht).deriv] at h
    exact h.lt_of_ne (abs_pos.mp (hc.trans_le (hl t ht)))

variable (hab : a ≤ b) (hu : ContinuousOn u (Icc a b))
include hm hd hc hl hab hu

theorem substitution (p : ℝ → ℝ≥0∞) :
    (∫⁻ t in Icc a b, p (u t)) =
      (∫⁻ v in uIoo (u a) (u b), p v / ENNReal.ofReal |d (Function.invFunOn u (Ioo a b) v)|) ∧
    (∫⁻ t in Icc a b, p (u t)) ≤
      (ENNReal.ofReal c)⁻¹ * ∫⁻ v in u '' Icc a b, p v :=
  ⟨IntervalSubstitution.lintegral hab hu hd (derivative_sign hm hd hc hl) p,
    IntervalSubstitution.lintegral_le hab hu hd (derivative_sign hm hd hc hl) hc hl p⟩

/-- A completed null set need not itself be Borel. -/
theorem preimage_null {N : Set ℝ} (hn : volume N = 0) :
    volume (u ⁻¹' N ∩ Icc a b) = 0 ∧ NullMeasurableSet (u ⁻¹' N ∩ Icc a b) volume := by
  obtain ⟨S,hsub,hS,h₀⟩ := exists_measurable_superset_of_null hn
  let p := S.indicator (fun _ => (1 : ℝ≥0∞))
  have hp : (∫⁻ v in u '' Icc a b, p v) = 0 := by
    refine le_zero_iff.mp ((setLIntegral_le_lintegral _ _).trans_eq ?_)
    rw [show p = _ from rfl,lintegral_indicator hS,lintegral_const,Measure.restrict_apply_univ,h₀,
      mul_zero]
  have hi := (substitution hm hd hc hl hab hu p).2
  rw [hp,mul_zero] at hi
  have ha : AEMeasurable (p ∘ u) (volume.restrict (Icc a b)) :=
    (measurable_const.indicator hS).comp_aemeasurable
      (hu.aestronglyMeasurable measurableSet_Icc).aemeasurable
  have he := (lintegral_eq_zero_iff' ha).mp (le_zero_iff.mp hi)
  have he' : ∀ᵐ x ∂volume.restrict (Icc a b), x ∉ u ⁻¹' N := by
    filter_upwards [he] with x hx hx'
    have h : p (u x) = 0 := hx
    unfold p at h
    rw [indicator_of_mem (hsub hx') _] at h
    exact one_ne_zero h
  have H : volume (u ⁻¹' N ∩ Icc a b) = 0 := by
    rw [← Measure.restrict_apply' measurableSet_Icc]
    simpa only [not_not,setOf_mem_eq] using ae_iff.mp he'
  exact ⟨H,NullMeasurableSet.of_null H⟩

end Curvature.Atoms

import Curvature.Heat.TimeProduct.Rule
import Curvature.Fourier.HyperplaneTrace.Slices

/-!
# Sharp two-sided estimate for compact tests

For `sc:fourier:hyperplane-trace`, use the bounded truncated
Fourier form on each horizontal section. The time product rule
works before the truncations are removed. Adding the two disjoint
halves of the time integral is essential for the factor one half.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Real ContDiff Distributions Topology
noncomputable section

namespace Curvature.Fourier.HyperplaneTrace
open Sobolev (L2Class Domain Hs Gradient axis classicalGradient)
open TimeSlices (length interval_eq)
open TimeSlices.Trace (form symmetric form_bound member)
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [FiniteDimensional ℂ E]
attribute [local instance 50] InnerProductSpace.complexToReal
local instance finite : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

omit [FiniteDimensional ℂ E] in
theorem mass_eq {n : ℕ} (φ : Test n E) :
    (∫ x, mass φ x) = ‖complexTest 1 φ‖^2 := by
  have hf : MemLp φ 2 volume := φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
  have hg := Sobolev.classicalGradient_memLp (φ.contDiff.of_le (by simp)) φ.hasCompactSupport 2
  change _ = ‖(complexModel n E).core φ‖^2
  rw [Model.norm_core,Sobolev.eLpNorm_two_sq hf,Sobolev.eLpNorm_two_sq hg]
  exact integral_add ((memLp_two_iff_integrable_sq_norm hf.1).mp hf)
    ((memLp_two_iff_integrable_sq_norm hg.1).mp hg)

def cost (φ : Test (1+d) E) (t : ℝ) :=
  ∫ y, mass φ (prependTime d (t,y))

omit [CompleteSpace E] [FiniteDimensional ℂ E] in
theorem cost_nonneg (φ : Test (1+d) E) (t : ℝ) : 0 ≤ cost φ t :=
  integral_nonneg fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

omit [CompleteSpace E] [FiniteDimensional ℂ E] in
theorem product_integrable (φ : Test (1+d) E) :
    Integrable (mass φ ∘ prependTime d) (volume.prod volume) :=
  (measurePreserving_prependTime d).integrable_comp_of_integrable (mass_integrable φ)

omit [CompleteSpace E] [FiniteDimensional ℂ E] in
theorem cost_integrable (φ : Test (1+d) E) : Integrable (cost φ) :=
  (product_integrable φ).integral_prod_left

omit [FiniteDimensional ℂ E] in
theorem cost_total (φ : Test (1+d) E) :
    (∫ t, cost φ t) = ‖complexTest 1 φ‖^2 := by
  have h : MeasurePreserving (prependTime d).toHomeomorph.toMeasurableEquiv
      (volume.prod volume) volume := measurePreserving_prependTime d
  exact ((integral_prod _ (product_integrable φ)).symm.trans (h.integral_comp' _)).trans (mass_eq φ)

omit [FiniteDimensional ℂ E] in
theorem cost_eq (φ : Test (1+d) E) (t : ℝ) :
    cost φ t = ‖complexTest 1 (sectionAt φ t)‖^2 + ‖path (vertical φ) t‖^2 := by
  let ψ := sectionAt (vertical φ) t
  have hh : MemLp ψ 2 volume := ψ.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport
  have he : ‖path (vertical φ) t‖^2 = ∫ y, ‖ψ y‖^2 := by
    rw [Lp.norm_def,eLpNorm_congr_ae (path_ae (vertical φ) t)]
    exact Sobolev.eLpNorm_two_sq hh
  rw [he,← mass_eq,← integral_add (mass_integrable _) ((memLp_two_iff_integrable_sq_norm hh.1).mp hh)]
  exact integral_congr_ae (.of_forall fun y => mass_split φ t y)

omit [FiniteDimensional ℂ E] in
theorem path_value (φ : Test (1+d) E) (t : ℝ) :
    Hs.physical zero_le_one (complexTest 1 (sectionAt φ t)) = path φ t :=
  Lp.ext ((complex_value _ _).trans (path_ae φ t).symm)

theorem increment (φ : Test (1+d) E) (n : ℕ) {a b : ℝ} (hab : a ≤ b) :
    |form n (path φ b) (path φ b) - form n (path φ a) (path φ a)| ≤
      ∫ t in a..b, cost φ t := by
  have hi : Integrable (path (vertical φ)) (length a b) :=
    ((path_mem (vertical φ)).mono_measure Measure.restrict_le_self).integrable (by norm_num)
  have hc := path_continuous φ hab
  have he := Heat.time_product (form n) hab hi hc (fun t ht => path_formula φ ht.1)
  have hi' := Heat.time_test_integrable (form n) hi hc
  have hs : (fun t => form n (path φ t) (path (vertical φ) t)) =
      (fun t => form n (path (vertical φ) t) (path φ t)) := funext fun _ => symmetric ..
  rw [he,hs,← two_mul,interval_eq hab,interval_eq hab,← integral_const_mul,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (integral_mono
    (hi'.const_mul 2).norm ((cost_integrable φ).mono_measure Measure.restrict_le_self)
    (fun t => ?_))
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),symmetric,
    ← path_value φ t,cost_eq]
  exact (mul_le_mul_of_nonneg_left (form_bound ..) (by norm_num : (0:ℝ) ≤ 2)).trans
    (by nlinarith only [sq_nonneg (‖complexTest 1 (sectionAt φ t)‖ - ‖path (vertical φ) t‖)])

theorem sharp_form (φ : Test (1+d) E) (n : ℕ) :
    form n (path φ 0) (path φ 0) ≤ 1/2 * ‖complexTest 1 φ‖^2 := by
  have hc := (compact φ).image continuous_fst
  obtain ⟨l,hl⟩ := hc.bddBelow
  obtain ⟨r,hr⟩ := hc.bddAbove
  let a := min 0 l - 1
  let b := max 0 r + 1
  have ha : a ≤ 0 := by unfold a; linarith [min_le_left (0:ℝ) l]
  have hb : 0 ≤ b := by unfold b; linarith [le_max_left (0:ℝ) r]
  have h₁ := increment φ n ha
  have h₂ := increment φ n hb
  have ht : a ∉ Prod.fst '' tsupport (function φ) := fun h =>
    (show a < l by unfold a; linarith [min_le_right (0:ℝ) l]).not_ge (hl h)
  have hs : b ∉ Prod.fst '' tsupport (function φ) := fun h =>
    (show r < b by unfold b; linarith [le_max_right (0:ℝ) r]).not_ge (hr h)
  rw [path_zero φ ht,map_zero] at h₁
  rw [path_zero φ hs,map_zero] at h₂
  have hi := cost_integrable φ
  have hx : (∫ t in a..(0:ℝ), cost φ t) + (∫ t in (0:ℝ)..b, cost φ t) ≤
      ‖complexTest 1 φ‖^2 := by
    rw [intervalIntegral.integral_add_adjacent_intervals hi.intervalIntegrable hi.intervalIntegrable,
      intervalIntegral.integral_of_le (ha.trans hb),← cost_total]
    exact setIntegral_le_integral hi (.of_forall (cost_nonneg φ))
  linarith only [(abs_le.mp h₁).2,(abs_le.mp h₂).1,hx]

theorem test_bound (φ : Test (1+d) E) :
    ‖complexTest (1/2) (sectionAt φ 0)‖^2 ≤ 1/2 * ‖complexTest 1 φ‖^2 := by
  obtain ⟨z,hz,hn⟩ := member (path φ 0) (by positivity) (sharp_form φ)
  have he : complexTest (1/2) (sectionAt φ 0) = z :=
    Hs.physical_injective (by norm_num) (by
      rw [hz]
      exact Lp.ext ((complex_value _ _).trans (path_ae φ 0).symm))
  rw [he]
  exact hn

end Curvature.Fourier.HyperplaneTrace

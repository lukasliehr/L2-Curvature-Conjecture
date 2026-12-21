import Curvature.Green.Capacity.EndTrace.Polar
import Curvature.Green.Capacity.EndTrace.Ray
import Curvature.Green.Capacity.Cube
import Curvature.Weighted.Basic

/-!
# Hardy and annular estimates in a Euclidean exterior

For `st:green:end-trace`, keep the full gradient on the right,
including the angular components. An outer cutoff is unnecessary
when the function vanishes in a neighbourhood of a closed tail.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology ContDiff Real
noncomputable section

namespace Curvature.Green.Capacity.EndTrace

open Harmonic (X)
open Angular (Sphere σ)
open Weighted (exterior)
open Sobolev (classicalGradient axis)

variable {a b T : ℝ} {U : Set X} {f : X → ℝ}

theorem directional_le (f : X → ℝ) (x : X) (θ : Sphere) :
    |fderiv ℝ f x (θ : X)| ≤ ‖classicalGradient f x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sq_abs,EuclideanSpace.real_norm_sq_eq]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => (θ : X) i)
    (fun i => fderiv ℝ f x (axis i))
  rw [← EuclideanSpace.real_norm_sq_eq,norm_eq_of_mem_sphere θ,one_pow,one_mul] at h
  conv_lhs => rw [← Sobolev.sum_coord_axis (θ : X),map_sum]
  simpa only [map_smul,smul_eq_mul] using! h

theorem on_ray (ha : 0 < a) (hab : a < b) (hb : b ≤ T)
    (ho : IsOpen U) (hu : shell a T ⊆ U) (hf : ContDiffOn ℝ 1 f U)
    (hz : ∀ x, T ≤ ‖x‖ → f x = 0) (θ : Sphere) :
    angularIntegral a T (fun x => |f x|^2 / ‖x‖^2) θ ≤
      4 * angularIntegral a T (fun x => ‖classicalGradient f x‖^2) θ ∧
    angularIntegral a b (fun x => |f x|^2) θ ≤
      ((b^2-a^2)/2) * angularIntegral a T (fun x => ‖classicalGradient f x‖^2) θ := by
  let c (t : ℝ) := t • (θ : X)
  let d (t : ℝ) := fderiv ℝ f (c t) (θ : X)
  let D (t : ℝ) := ‖classicalGradient f (c t)‖
  have hc : Continuous c := continuous_id.smul continuous_const
  have hs : MapsTo c (Icc a T) U := fun _ h => hu (in_shell ha θ h)
  have he (t : ℝ) (ht : t ∈ Icc a T) : HasDerivAt (f ∘ c) (d t) t := by
    have hc' : HasDerivAt c (θ : X) t := by
      simpa only [one_smul] using (hasDerivAt_id' t).smul_const (θ : X)
    exact ((hf.contDiffAt (ho.mem_nhds (hs ht))).differentiableAt
      one_ne_zero).hasFDerivAt.comp_hasDerivAt t hc'
  have hd : ContinuousOn d (Icc a T) :=
    ((hf.continuousOn_fderiv_of_isOpen ho le_rfl).comp hc.continuousOn hs).clm_apply continuousOn_const
  have hD : ContinuousOn D (Icc a T) :=
    ((Cube.continuous_gradient ho hf).comp hc.continuousOn hs).norm
  have h₀ : (f ∘ c) T = 0 := hz _ (radial_norm θ (ha.le.trans (hab.le.trans hb))).ge
  obtain ⟨hl,hr⟩ := radial ha hab hb (hf.continuousOn.comp hc.continuousOn hs) hd hD he
    (fun _ _ => directional_le _ _ _) h₀
  constructor
  · refine le_trans (le_of_eq ?_) hl
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    have hp := ha.trans_le ht.1
    change t^2 * (|f (t • (θ:X))|^2 / ‖t • (θ:X)‖^2) = f (t • (θ:X))^2
    rw [sq_abs,radial_norm θ hp.le,mul_div_cancel₀ _ (pow_ne_zero 2 hp.ne')]
  · simp only [angularIntegral,sq_abs]
    exact hr

theorem restrict_tail (hf : ContinuousOn f (shell a T)) (hz : ∀ x, T ≤ ‖x‖ → f x = 0) :
    IntegrableOn f (exterior a) ∧ (∫ x in exterior a, f x) = ∫ x in annulus a T, f x := by
  have hm := (exterior a).isOpen.measurableSet
  have he : (exterior a : Set X).indicator f = (annulus a T).indicator f := by
    funext x
    by_cases h : a < ‖x‖
    · rw [indicator_of_mem (show x ∈ (exterior a : Set X) from h)]
      by_cases hh : ‖x‖ < T
      · exact (indicator_of_mem (show x ∈ annulus a T from ⟨h,hh⟩) _).symm
      · rw [indicator_of_notMem (show x ∉ annulus a T from fun hx => hh hx.2),hz x (not_lt.mp hh)]
    · rw [indicator_of_notMem (show x ∉ (exterior a : Set X) from h),
        indicator_of_notMem (show x ∉ annulus a T from fun hx => h hx.1)]
  rw [← integrable_indicator_iff hm,← integral_indicator hm,he,
    integrable_indicator_iff annulus_open.measurableSet,integral_indicator annulus_open.measurableSet]
  exact ⟨(hf.integrableOn_compact shell_compact).mono_set annulus_sub,rfl⟩

theorem bounds (ha : 0 < a) (hab : a < b) (hb : b ≤ T)
    (ho : IsOpen U) (hu : shell a T ⊆ U) (hf : ContDiffOn ℝ 1 f U)
    (hz : ∀ x, T ≤ ‖x‖ → f =ᶠ[𝓝 x] 0) :
    IntegrableOn (fun x => |f x|^2 / ‖x‖^2) (exterior a) ∧
    IntegrableOn (fun x => ‖classicalGradient f x‖^2) (exterior a) ∧
    (∫ x in exterior a, |f x|^2 / ‖x‖^2) ≤ 4 * ∫ x in exterior a, ‖classicalGradient f x‖^2 ∧
    (∫ x in annulus a b, |f x|^2) ≤
      ((b^2-a^2)/2) * ∫ x in exterior a, ‖classicalGradient f x‖^2 := by
  have hc := hf.continuousOn.mono hu
  have hv : ContinuousOn (fun x => |f x|^2 / ‖x‖^2) (shell a T) :=
    (hc.abs.pow 2).div (continuous_norm.continuousOn.pow 2)
      (fun x hx => pow_ne_zero 2 (ha.trans_le hx.1).ne')
  have hd : ContinuousOn (fun x => ‖classicalGradient f x‖^2) (shell a T) :=
    (((Cube.continuous_gradient ho hf).mono hu).norm.pow 2)
  have hw : ContinuousOn (fun x => |f x|^2) (shell a b) :=
    (hc.abs.pow 2).mono fun _ hx => ⟨hx.1,hx.2.trans hb⟩
  have h₀ (x) (hx : T ≤ ‖x‖) : f x = 0 := (hz x hx).eq_of_nhds
  obtain ⟨hi,h₁⟩ := restrict_tail hv (fun x hx => by simp [h₀ x hx])
  obtain ⟨hj,h₂⟩ := restrict_tail hd (fun x hx => by
    have hh : classicalGradient f x = 0 := by
      ext i
      simp [classicalGradient,(hz x hx).fderiv_eq]
    simp [hh])
  obtain ⟨hm,he⟩ := polar ha hd
  obtain ⟨hmv,hev⟩ := polar ha hv
  obtain ⟨hmw,hew⟩ := polar ha hw
  rw [h₁,h₂,he,hev,hew,← integral_const_mul,← integral_const_mul]
  exact ⟨hi,hj,integral_mono hmv (hm.const_mul _) (fun θ => (on_ray ha hab hb ho hu hf h₀ θ).1),
    integral_mono hmw (hm.const_mul _) (fun θ => (on_ray ha hab hb ho hu hf h₀ θ).2)⟩

end Curvature.Green.Capacity.EndTrace

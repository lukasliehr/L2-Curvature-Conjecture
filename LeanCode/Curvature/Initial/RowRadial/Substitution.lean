import Curvature.Initial.RowRadial.Mass

/-!
# One radius at fixed values of all other variables

The angular factor may depend on all other coordinates. Its
pointwise representative is required only on the spectral set.
The absolute integral estimate enables a further product
substitution using the same measurable angular representative.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.RowRadial
open Angular (Sphere Space σ)
open DiagonalCaps (Geometry Caps Side)
open StructuredSymbol (Pair)
open Inversion (Seed)
open CompactPair (Coefficient Admissible wave frequencies)
open Coarea.Polar (radial)
open Differentiate (unit normalization)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false


open Coarea.Polar (weight weighted polar_complex polar_nonneg)
open Atoms.FourierScale (kernel)

def orient (j : Bool) (a : ℂ) : ℂ := if j then star a else a

theorem orient_measurable (j : Bool) : Measurable (orient j) := by
  cases j
  · exact measurable_id
  exact Complex.conjCLE.continuous.measurable

theorem orient_integral (j : Bool) (f : ℝ → ℂ) :
    orient j (∫ r, f r ∂radial) = ∫ r, orient j (f r) ∂radial := by
  cases j
  · rfl
  exact (integral_conj (μ := radial) (f := f)).symm

variable {A : Caps} (D : Side A) (f : D.inputs)
variable {r : ℝ} (u : Seed) (x : Space)

theorem unit_ray (w : Sphere) (hr : 0 < r) : unit (r • w.val) = w := by
  have hn : ‖r • w.val‖ = r := by
    rw [norm_smul,Real.norm_of_nonneg hr.le,norm_eq_of_mem_sphere,mul_one]
  apply Subtype.ext
  rw [Differentiate.unit_apply (norm_pos_iff.mp (hn.symm ▸ hr)),hn,inv_smul_smul₀ hr.ne']

theorem weighted_pulse (w : Sphere) (hr : 0 < r) :
    r ^ 2 • pulse D f u x (r • w.val) =
      kernel r (u (x,w)) * ((r:ℂ) * D.rep f (r • w.val)) := by
  have hn : ‖r • w.val‖ = r := by
    rw [norm_smul,Real.norm_of_nonneg hr.le,norm_eq_of_mem_sphere,mul_one]
  rw [pulse,wave,hn,unit_ray w hr,Complex.real_smul,Complex.ofReal_pow,kernel,
    Complex.ofReal_mul,mul_comm _ Complex.I,mul_assoc Complex.I]
  field_simp [Complex.ofReal_ne_zero.mpr hr.ne']

variable (j : Bool) {F : Space → ℂ} {a : Sphere → ℂ}
    (he : ∀ ξ ∈ D.spectral, F ξ = a (unit ξ) * orient j (pulse D f u x ξ))

include he

theorem integrate_ray (w : Sphere) (hw : w ∉ exceptional D f) :
    (∫ r, weighted (D.spectral.indicator F) (r,w) ∂radial) =
      D.cap.indicator (fun z => a z * orient j (ray D f u x z)) w := by
  by_cases hm : w ∈ D.cap
  · rw [indicator_of_mem hm,ray,profile_apply D f hw,orient_integral,← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with r hr
    have hr' : 0 < r := hr
    rw [← weighted_pulse D f u x w hr',weighted]
    by_cases hξ : r • w.val ∈ D.spectral
    · rw [indicator_of_mem hξ,he _ hξ,unit_ray w hr']
      cases j <;> simp [orient,Complex.real_smul,mul_left_comm]
    rw [indicator_of_notMem hξ]
    simp [pulse,D.rep_off f hξ,orient]
  rw [indicator_of_notMem hm]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with r hr
  have hξ : r • w.val ∉ D.spectral := fun hξ => hm ((D.spectral_polar w hr).mp hξ).2
  simp [weighted,hξ]

theorem substitute (hF : Measurable F) (hi : IntegrableOn F D.spectral volume) :
    (∫ ξ in D.spectral, F ξ) =
      (∫ w in D.cap, a w * orient j (ray D f u x w) ∂σ) := by
  have hm := hF.indicator D.spectral_borel
  rw [← integral_indicator D.spectral_borel,
    (polar_complex hm (integrable_indicator_iff D.spectral_borel |>.mpr hi)).2.1,
    ← integral_indicator (A.cap_borel D.center)]
  exact integral_congr_ae ((good D f).mono fun w hw => integrate_ray D f u x j he w hw)

theorem substitute_bound (hF : Measurable F) :
    (∫⁻ w in D.cap, ‖a w * orient j (ray D f u x w)‖ₑ ∂σ) ≤
      ∫⁻ ξ in D.spectral, ‖F ξ‖ₑ := by
  have hm := hF.indicator D.spectral_borel
  rw [← lintegral_indicator D.spectral_borel,← lintegral_indicator (A.cap_borel D.center)]
  have hid {X : Type} (s : Set X) (v : X → ℂ) :
      s.indicator (fun x => ‖v x‖ₑ) = fun x => ‖s.indicator v x‖ₑ := by
    funext y
    by_cases hy : y ∈ s <;> simp [hy]
  rw [hid,hid,(polar_nonneg hm.enorm).2.1]
  refine lintegral_mono_ae ?_
  filter_upwards [good D f] with w hw
  rw [← integrate_ray D f u x j he w hw]
  refine (enorm_integral_le_lintegral_enorm _).trans_eq ?_
  exact lintegral_congr fun r => by rw [weighted,enorm_smul,Real.enorm_of_nonneg (sq_nonneg _),weight]

end Curvature.Initial.RowRadial

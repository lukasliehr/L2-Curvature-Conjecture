import Curvature.Analysis.CalderonZygmund.Interpolation.Testing
import Curvature.Calculus.LayerCake
import Curvature.Calculus.Powers

/-!
# Integrating the two sides of a height split

Lemma 11.19 (`st:cz-a:interpolation`). Both kernels are functions of
the input representative alone. The origin in the value variable is
handled before using a negative power in the tail formula.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology Real
noncomputable section

namespace Curvature.Elliptic.CZ
namespace Interpolation

def above (f : X → ℂ) : Set (ℝ × X) := {z | z.1 < ‖f z.2‖}

def piece (p r : ℝ) (f : X → ℂ) (S : Set (ℝ × X)) (t : ℝ) (x : X) :=
  S.indicator (fun z => ENNReal.ofReal (z.1 ^ (p-r-1)) * ‖f z.2‖ₑ ^ r) (t,x)

def layer (p r : ℝ) (f : X → ℂ) (S : Set (ℝ × X)) (t : ℝ) :=
  ∫⁻ x, piece p r f S t x

variable {p r : ℝ} {f : X → ℂ} {S : Set (ℝ × X)}

theorem above_measurable (hf : Measurable f) : MeasurableSet (above f) :=
  measurableSet_lt measurable_fst (hf.comp measurable_snd).norm

theorem piece_measurable (hf : Measurable f) (hS : MeasurableSet S) :
    Measurable (Function.uncurry (piece p r f S)) :=
  ((measurable_fst.pow_const _).ennreal_ofReal.mul
    ((hf.comp measurable_snd).enorm.pow_const _)).indicator hS

theorem layer_measurable (hf : Measurable f) (hS : MeasurableSet S) :
    Measurable (layer p r f S) :=
  (piece_measurable hf hS).lintegral_prod_right'

theorem split_above (h : r < p) (hr : 0 < r) (f : X → ℂ) (x : X) :
    (∫⁻ t in Ioi (0 : ℝ), piece p r f (above f) t x) =
      ‖f x‖ₑ ^ p / ENNReal.ofReal (p-r) := by
  have he : (fun t => piece p r f (above f) t x) =
      (Iio ‖f x‖).indicator (fun t => ENNReal.ofReal (t ^ (p-r-1)) * ‖f x‖ₑ ^ r) := by
    funext t
    by_cases ht : t < ‖f x‖ <;> simp [piece,above,indicator,ht]
  rw [he,setLIntegral_indicator measurableSet_Iio,inter_comm,Ioi_inter_Iio,
    lintegral_mul_const' _ _ (by finiteness),power_integral_finite (sub_pos.mpr h) (norm_nonneg _),
    ofReal_norm,div_eq_mul_inv,div_eq_mul_inv,mul_right_comm,← ENNReal.rpow_add_of_nonneg _ _ (sub_pos.mpr h).le hr.le,
    sub_add_cancel]

theorem split_below (h : p < r) (hp : 0 < p) (f : X → ℂ) (x : X) :
    (∫⁻ t in Ioi (0 : ℝ), piece p r f (above f)ᶜ t x) =
      ‖f x‖ₑ ^ p / ENNReal.ofReal (r-p) := by
  have hr := hp.trans h
  by_cases hx : f x = 0
  · have he (t : ℝ) : piece p r f (above f)ᶜ t x = 0 := by
      simp [piece,indicator,hx,ENNReal.zero_rpow_of_pos hr]
    simp [he,hx,ENNReal.zero_rpow_of_pos hp]
  have hy := norm_pos_iff.mpr hx
  have he : (fun t => piece p r f (above f)ᶜ t x) =
      (Ici ‖f x‖).indicator (fun t => ENNReal.ofReal (t ^ (-(r-p)-1)) * ‖f x‖ₑ ^ r) := by
    funext t
    simp [piece,above,indicator,not_lt,neg_sub]
  rw [he,setLIntegral_indicator measurableSet_Ici,inter_eq_left.mpr (Ici_subset_Ioi.mpr hy),
    lintegral_mul_const' _ _ (by finiteness),power_integral_tail_closed (sub_pos.mpr h) hy,
    ofReal_norm,div_eq_mul_inv,div_eq_mul_inv,mul_right_comm,← ENNReal.rpow_add_of_add_pos enorm_ne_top _ _
      (by linarith : 0 < -(r-p)+r),show -(r-p)+r = p by ring]

theorem layer_integral (hp : 0 < p) (hf : Measurable f) (hS : MeasurableSet S)
    {d : ℝ} (hd : 0 < d)
    (he : ∀ x, (∫⁻ t in Ioi (0 : ℝ), piece p r f S t x) =
      ‖f x‖ₑ ^ p / ENNReal.ofReal d) :
    (∫⁻ t in Ioi (0 : ℝ), layer p r f S t) =
      eLpNorm f (ENNReal.ofReal p) volume ^ p / ENNReal.ofReal d := by
  unfold layer
  rw [lintegral_lintegral_swap (piece_measurable hf hS).aemeasurable, norm_power hp]
  simp_rw [he, div_eq_mul_inv]
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hd).ne')]

end Interpolation
end Curvature.Elliptic.CZ

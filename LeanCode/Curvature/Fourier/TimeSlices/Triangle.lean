import Curvature.Fourier.TimeSlices.Integrate
import Curvature.Sobolev.WeakDerivative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

/-!
# Triangular Fubini for Bochner primitives

For Lemmas 4.46 and 22.13 the diagonal is immaterial. We use strict
inequalities for both sections and interval integrals for increments.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Fourier.TimeSlices
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {a b : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def window (a b : ℝ) : Opens ℝ := ⟨Ioo a b,isOpen_Ioo⟩

abbrev length (a b : ℝ) : Measure ℝ := volume.restrict (Ioo a b)

theorem triangle {f : ℝ → ℝ → E}
    (hf : Integrable (Function.uncurry f) ((length a b).prod (length a b))) :
    (∫ t, ∫ s in a..t, f t s ∂volume ∂length a b) =
      ∫ s, ∫ t in s..b, f t s ∂volume ∂length a b := by
  let G (t s : ℝ) := if s < t then f t s else 0
  have hG : Integrable (Function.uncurry G) ((length a b).prod (length a b)) :=
    hf.indicator (measurableSet_lt measurable_snd measurable_fst)
  refine Eq.trans ?_ ((integral_integral_swap (f := G) hG).trans ?_)
  · refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hu : G t = (Iio t).indicator (f t) := rfl
    rw [intervalIntegral.integral_of_le ht.1.le,integral_Ioc_eq_integral_Ioo,hu,
      integral_indicator measurableSet_Iio,length,Measure.restrict_restrict measurableSet_Iio,
      Iio_inter_Ioo,min_eq_left ht.2.le]
  · refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hu : (fun t => G t s) = (Ioi s).indicator (fun t => f t s) := rfl
    have he : Ioi s ∩ Ioo a b = Ioo s b := by
      exact Subset.antisymm (fun _ hx => ⟨hx.1,hx.2.2⟩)
        (fun _ hx => ⟨hx.1,hs.1.trans hx.1,hx.2⟩)
    rw [intervalIntegral.integral_of_le hs.2.le,integral_Ioc_eq_integral_Ioo,hu,
      integral_indicator measurableSet_Ioi,length,Measure.restrict_restrict measurableSet_Ioi,he]

theorem interval_eq {f : ℝ → E} (hab : a ≤ b) :
    (∫ s in a..b, f s) = ∫ s, f s ∂length a b := by
  rw [intervalIntegral.integral_of_le hab,integral_Ioc_eq_integral_Ioo]

theorem integrable_pair {A B C : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    [NormedAddCommGroup C] [NormedSpace ℝ A] [NormedSpace ℝ B] [NormedSpace ℝ C]
    {u : ℝ → A} {v : ℝ → B} (L : A →L[ℝ] B →L[ℝ] C)
    (hu : Integrable u (length a b)) (hv : Integrable v (length a b)) :
    Integrable (fun z : ℝ × ℝ => L (u z.1) (v z.2)) ((length a b).prod (length a b)) := by
  have hm : AEStronglyMeasurable (fun z : ℝ × ℝ => L (u z.1) (v z.2))
      ((length a b).prod (length a b)) :=
    L.continuous₂.comp_aestronglyMeasurable (hu.1.comp_fst.prodMk hv.1.comp_snd)
  refine ((hu.norm.mul_prod hv.norm).const_mul ‖L‖).mono' hm ?_
  filter_upwards with z
  exact (L.le_opNorm₂ _ _).trans_eq (mul_assoc ..)

end Curvature.Fourier.TimeSlices

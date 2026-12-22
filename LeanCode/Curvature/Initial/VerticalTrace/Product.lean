import Curvature.Initial.VerticalTrace.Area
import Curvature.Initial.VerticalTrace.Lines

/-!
# Integrating the line estimate in orthogonal coordinates

Lemma `st:fd089-2:traces`.  The horizontal measure is Lebesgue
measure in the given isometric coordinates.  The induced area
costs at most the factor √5.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Real ContDiff Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.Bounds
open Angular (Sphere Space)
open Parabolic.Graph (Field Plane point pointMap)
open Sobolev (classicalGradient Gradient)
open Inversion (Seed)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

variable {g : Field} {u : Seed} {w : Sphere}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : Space → E}

namespace VerticalTrace

theorem nonneg (F : Space → E) (x : Space) : 0 ≤ integrand F x :=
  mul_nonneg (norm_nonneg _) (norm_nonneg _)

theorem line_mass (c : Coordinates u w) (hf : ContDiff ℝ 1 F) (hk : HasCompactSupport F)
    (y : Plane) (t : ℝ) :
    ‖F (c.fibre y t)‖ₑ ^ 2 ≤ ∫⁻ z, ‖integrand F (c.fibre y z)‖ₑ := by
  have hi := c.vertical_isometry y
  have hh : Integrable (fun z => integrand F (c.fibre y z)) volume :=
    ((integrand_continuous hf).comp hi.continuous).integrable_of_hasCompactSupport
      ((integrand_compact hk).comp_isClosedEmbedding hi.isClosedEmbedding)
  have he := ENNReal.ofReal_le_ofReal (line c hf hk y t)
  rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm,
    ofReal_integral_eq_lintegral_ofReal hh (.of_forall fun _ => nonneg _ _)] at he
  simpa only [← ofReal_norm,Real.norm_of_nonneg (nonneg F _)] using he

theorem mass (hf : ContDiff ℝ 1 F) :
    (∫⁻ x, ‖integrand F x‖ₑ) ≤ eLpNorm F 2 volume * eLpNorm (classicalGradient F) 2 volume := by
  have h := eLpNorm_smul_le_mul_eLpNorm (μ := volume) (p := 2) (q := 2) (r := 1)
    (f := fun x => ‖classicalGradient F x‖) (φ := fun x => ‖F x‖)
    (Sobolev.classicalGradient_continuous hf).norm.aestronglyMeasurable
    hf.continuous.norm.aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_enorm,eLpNorm_norm,eLpNorm_norm] at h
  exact h

theorem planar (c : Coordinates u w) (s : ℝ) (hf : ContDiff ℝ 1 F) (hk : HasCompactSupport F) :
    eLpNorm (fun y => F (c.chart (s,y))) 2 volume ^ 2 ≤
      eLpNorm F 2 volume * eLpNorm (classicalGradient F) 2 volume := by
  let G := fun y => F (c.chart (s,y))
  have hsq : eLpNorm G 2 volume ^ 2 = ∫⁻ y, ‖G y‖ₑ ^ 2 := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (f := G) (μ := volume) (p := 2) two_ne_zero
  have hm := (integrand_continuous hf).enorm.measurable
  refine hsq.trans_le (le_trans ?_ (mass hf))
  rw [← c.vertical_volume.lintegral_comp hm,lintegral_prod (fun z : Plane × ℝ => ‖integrand F (Function.uncurry c.fibre z)‖ₑ)
    (hm.comp c.vertical_volume.measurable).aemeasurable]
  refine lintegral_mono fun y => ?_
  have h := line_mass c hf hk y (c.slice s y)
  rw [c.vertical_chart s y] at h
  exact h

end VerticalTrace

namespace GraphData
variable (d : GraphData g u) (w : Sphere) (s : ℝ)

theorem trace_strong (hf : ContDiff ℝ 1 F) (hk : HasCompactSupport F) :
    eLpNorm (fun x => F x.val) 2 (d.area w s)^2 ≤ ENNReal.ofReal (√5) *
      eLpNorm F 2 volume * eLpNorm (classicalGradient F) 2 volume := by
  rw [mul_assoc]
  exact (d.trace_density w s hf.continuous).trans
    (mul_le_mul_right (VerticalTrace.planar (d.coords w) s hf hk) _)

theorem trace_product (hf : ContDiff ℝ 1 F) (hk : HasCompactSupport F) :
    eLpNorm (fun x => F x.val) 2 (d.area w s)^2 ≤ ENNReal.ofReal (2*√5) *
      eLpNorm F 2 volume * eLpNorm (classicalGradient F) 2 volume :=
  (d.trace_strong w s hf hk).trans (mul_le_mul_left (mul_le_mul_left
    (ENNReal.ofReal_le_ofReal (by linarith [Real.sqrt_nonneg (5:ℝ)] : √5 ≤ 2*√5)) _) _)

end GraphData
end Curvature.Initial.Bounds

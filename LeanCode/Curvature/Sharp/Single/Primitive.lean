import Curvature.Sharp.Setting.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Ray integrals on a planar slab

Definition `st:sharp-a:single-def` (1). On a ray where the full
absolute integral is infinite, every partial integral is assigned
zero. A single exceptional set of spatial points works for all times.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Sharp

variable {E : Type*} [NormedAddCommGroup E] {T t : ℝ} {f g : ℝ × X → E} {x : X}

def majorant (T : ℝ) (f : ℝ × X → E) (x : X) : ℝ≥0∞ :=
  ∫⁻ s, ‖f (s,x)‖ₑ ∂time T

theorem measurable_majorant (T : ℝ) (hf : StronglyMeasurable f) :
    Measurable (majorant T f) := hf.enorm.lintegral_prod_left'

omit [NormedAddCommGroup E] in
theorem ae_rays (he : f =ᵐ[slab T] g) :
    ∀ᵐ x ∂volume, (fun s => f (s,x)) =ᵐ[time T] (fun s => g (s,x)) :=
  Measure.ae_ae_eq_curry_of_prod
    ((Measure.measurePreserving_swap (μ := volume) (ν := time T)).quasiMeasurePreserving.ae_eq_comp he)

theorem majorant_congr_ray (h : (fun s => f (s,x)) =ᵐ[time T] (fun s => g (s,x))) :
    majorant T f x = majorant T g x :=
  lintegral_congr_ae (h.mono fun _ he => congrArg (‖·‖ₑ) he)

theorem majorant_congr (he : f =ᵐ[slab T] g) : majorant T f =ᵐ[volume] majorant T g :=
  (ae_rays he).mono fun _ h => majorant_congr_ray h

theorem ray_integrable (hf : StronglyMeasurable f) (h : majorant T f x < ⊤) :
    Integrable (fun s => f (s,x)) (time T) :=
  ⟨(hf.comp_measurable measurable_prodMk_right).aestronglyMeasurable,
    hasFiniteIntegral_iff_enorm.mpr h⟩

variable [NormedSpace ℝ E]

def primitive (T : ℝ) (f : ℝ × X → E) (z : ℝ × X) : E :=
  if majorant T f z.2 < ⊤ then ∫ s in Icc 0 z.1, f (s,z.2) ∂time T else 0

theorem primitive_eq (h : majorant T f x < ⊤) (t : ℝ) :
    primitive T f (t,x) = ∫ s in Icc 0 t, f (s,x) ∂time T := if_pos h

theorem primitive_eq_volume (ht : t ∈ Icc 0 T) (h : majorant T f x < ⊤) :
    primitive T f (t,x) = ∫ s in Icc 0 t, f (s,x) := by
  rw [primitive_eq h,time,Measure.restrict_restrict_of_subset (Icc_subset_Icc le_rfl ht.2)]

theorem primitive_zero (h : majorant T f x = ⊤) (t : ℝ) : primitive T f (t,x) = 0 :=
  if_neg (not_lt.mpr h.ge)

theorem primitive_congr_ray (h : (fun s => f (s,x)) =ᵐ[time T] (fun s => g (s,x))) (t : ℝ) :
    primitive T f (t,x) = primitive T g (t,x) := by
  simp only [primitive,majorant_congr_ray h]
  split
  · exact integral_congr_ae (ae_restrict_of_ae h)
  · rfl

theorem primitive_congr (he : f =ᵐ[slab T] g) :
    ∀ᵐ x ∂volume, ∀ t : ℝ, primitive T f (t,x) = primitive T g (t,x) :=
  (ae_rays he).mono fun _ h => primitive_congr_ray h

theorem primitive_change (he : f =ᵐ[slab T] g) :
    ∀ᵐ x ∂volume, majorant T f x = majorant T g x ∧
      ∀ t : ℝ, primitive T f (t,x) = primitive T g (t,x) :=
  (majorant_congr he).and (primitive_congr he)

theorem primitive_measurable (T : ℝ) (hf : StronglyMeasurable f) :
    StronglyMeasurable (primitive T f) := by
  let W := {u : (ℝ × X) × ℝ | u.2 ∈ Icc 0 u.1.1}
  have hw : MeasurableSet W :=
    (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
  have hm := (hf.comp_measurable
    (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).indicator hw
  let U := {z : ℝ × X | majorant T f z.2 < ⊤}
  have hu : MeasurableSet U :=
    measurableSet_lt ((measurable_majorant T hf).comp measurable_snd) measurable_const
  convert (hm.integral_prod_right' (ν := time T)).indicator hu using 1
  funext z
  symm
  have he : (fun s => W.indicator (fun u => f (u.2,u.1.2)) (z,s)) =
      (Icc 0 z.1).indicator (fun s => f (s,z.2)) := rfl
  change U.indicator (fun u => ∫ s, W.indicator (fun v => f (v.2,v.1.2)) (u,s) ∂time T) z = _
  rw [indicator_apply,he,integral_indicator measurableSet_Icc]
  rfl

theorem primitive_continuous (hf : StronglyMeasurable f) (T : ℝ) (x : X) :
    ContinuousOn (fun t => primitive T f (t,x)) (Icc 0 T) := by
  rcases lt_or_eq_of_le (le_top : majorant T f x ≤ ⊤) with h|h
  · exact (intervalIntegral.continuousOn_primitive_Icc
      (show IntegrableOn (fun s => f (s,x)) (Icc 0 T) volume from ray_integrable hf h)).congr
        (fun _ ht => primitive_eq_volume ht h)
  · exact continuousOn_const.congr (fun _ _ => primitive_zero h _)

end Curvature.Sharp

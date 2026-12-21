import Curvature.Fourier.ProductL2.Separable
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Measurable L² slice maps

Part 1, `st:fourier:product-L2`. Slice formation is defined everywhere.
On the measurable exceptional set where the slice is not in L² we use
the zero class. The exceptional set need not be null for a general
jointly measurable function.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

noncomputable section

namespace Curvature.Fourier.ProductL2

variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] {μ : Measure X} {ν : Measure Y} {f : X × Y → E}

open scoped Classical in
def slice (ν : Measure Y) (f : X × Y → E) (x : X) : Lp E 2 ν :=
  if h : MemLp (fun y => f (x,y)) 2 ν then h.toLp _ else 0

omit [MeasurableSpace X] in
theorem slice_eq {x : X} (h : MemLp (fun y => f (x,y)) 2 ν) :
    slice ν f x = h.toLp _ := dif_pos h

omit [MeasurableSpace X] in
theorem slice_zero {x : X} (h : ¬ MemLp (fun y => f (x,y)) 2 ν) :
    slice ν f x = 0 := dif_neg h

omit [MeasurableSpace X] in
theorem coe_slice {x : X} (h : MemLp (fun y => f (x,y)) 2 ν) :
    ⇑(slice ν f x) =ᵐ[ν] fun y => f (x,y) := by
  rw [slice_eq h]
  exact h.coeFn_toLp

omit [MeasurableSpace X] in
theorem slice_of_ae {x : X} {v : Lp E 2 ν} (h : (fun y => f (x,y)) =ᵐ[ν] v) :
    slice ν f x = v := by
  apply Lp.ext
  exact (coe_slice ((Lp.memLp v).ae_eq h.symm)).trans h

theorem slice_square {A : Type*} [MeasurableSpace A] (η : Measure A) (g : A → E) :
    eLpNorm g 2 η ^ 2 = ∫⁻ x, ‖g x‖ₑ ^ 2 ∂η := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (f := g) (μ := η) (p := 2) two_ne_zero

variable [SFinite ν]

theorem measurable_norm (ν : Measure Y) [SFinite ν] (hf : StronglyMeasurable f) :
    Measurable fun x => eLpNorm (fun y => f (x,y)) 2 ν := by
  simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
  exact ((hf.enorm.pow_const _).lintegral_prod_right').pow_const _

theorem measurable_good (ν : Measure Y) [SFinite ν] (hf : StronglyMeasurable f) :
    MeasurableSet {x | MemLp (fun y => f (x,y)) 2 ν} := by
  have he (x : X) : AEStronglyMeasurable (fun y => f (x,y)) ν :=
    (hf.comp_measurable measurable_prodMk_left).aestronglyMeasurable
  simp only [MemLp, he, true_and]
  exact measurableSet_lt (measurable_norm ν hf) measurable_const

theorem measurable_dist_slice (ν : Measure Y) [SFinite ν] (hf : StronglyMeasurable f)
    (b : Lp E 2 ν) : Measurable fun x => dist (slice ν f x) b := by
  classical
  let g (z : X × Y) := f z - b z.2
  have hg : StronglyMeasurable g :=
    hf.sub ((Lp.stronglyMeasurable b).comp_measurable measurable_snd)
  let A := {x | MemLp (fun y => f (x,y)) 2 ν}
  have he : (fun x => dist (slice ν f x) b) =
      fun x => if x ∈ A then (eLpNorm (fun y => g (x,y)) 2 ν).toReal else dist 0 b := by
    funext x
    by_cases h : x ∈ A
    · rw [if_pos h, Lp.dist_edist, Lp.edist_def]
      exact congrArg ENNReal.toReal (eLpNorm_congr_ae ((coe_slice h).sub EventuallyEq.rfl))
    · rw [if_neg h, slice_zero h]
  rw [he]
  exact Measurable.ite (measurable_good ν hf) (measurable_norm ν hg).ennreal_toReal measurable_const

theorem stronglyMeasurable_slice (ν : Measure Y) [SFinite ν]
    [SeparableSpace (Lp ℝ 2 ν)] [SeparableSpace E] (hf : StronglyMeasurable f) :
    StronglyMeasurable (slice ν f) := by
  letI := separable ν E
  exact stronglyMeasurable_of_dist _ (measurable_dist_slice ν hf)

theorem slice_mem (hf : StronglyMeasurable f) (hm : MemLp f 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, MemLp (fun y => f (x,y)) 2 ν := by
  have hh := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
    two_ne_zero ENNReal.ofNat_ne_top).mp hm.2
  have ha := hf.enorm.pow_const (2:ℝ≥0∞).toReal
  rw [lintegral_prod _ ha.aemeasurable] at hh
  filter_upwards [ae_lt_top ha.lintegral_prod_right' hh.ne] with x hx
  exact ⟨(hf.comp_measurable measurable_prodMk_left).aestronglyMeasurable,
    (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
      two_ne_zero ENNReal.ofNat_ne_top).mpr hx⟩

/-- Tonelli with the precise representatives. The norm is allowed to be infinite. -/
theorem norm_eq (hf : StronglyMeasurable f) {F : X → Lp E 2 ν}
    (h : ∀ᵐ x ∂μ, (fun y => f (x,y)) =ᵐ[ν] F x) :
    eLpNorm f 2 (μ.prod ν) = eLpNorm F 2 μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofNat]
  simp only [ENNReal.rpow_two]
  rw [lintegral_prod _ (hf.enorm.pow_const (2:ℕ)).aemeasurable]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [h] with x hx
  rw [← slice_square, eLpNorm_congr_ae hx, Lp.enorm_def]

end Curvature.Fourier.ProductL2

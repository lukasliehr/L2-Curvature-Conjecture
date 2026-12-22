import Curvature.Measure.ExtendedHolder
import Curvature.Sharp.Setting.Mixed

/-!
# Norm inequalities in the transported chart

`st:fd114-1:mixed-norms`. On `[0,s] × ℝ²` the five extended seminorms are the mixed norms
`S = L²_y L^∞_t` and `Q = L^∞_y L²_t` for Lebesgue measure and the norms in `L²`, `L⁴` and `L^∞` of
`w dt dy`. They are defined by power integrals and essential suprema of functions with values in
`[0,∞]`. All rules follow from the rules for one integral and one essential supremum.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry

open Sharp (X time slab)

/-- The measure `w dt dy` on `[0,s] × ℝ²`. -/
def weighted (s : ℝ) (w : ℝ × X → ℝ) : Measure (ℝ × X) :=
  (slab s).withDensity fun z => ENNReal.ofReal (w z)

/-- The time norm in the definition of `S`, as a function of `y`. -/
def timeSup (s : ℝ) (f : ℝ × X → ℝ≥0∞) (y : X) : ℝ≥0∞ := essSup (fun t => f (t,y)) (time s)

/-- The time norm in the definition of `Q`, as a function of `y`. -/
def timeSquare (s : ℝ) (f : ℝ × X → ℝ≥0∞) (y : X) : ℝ≥0∞ :=
  (∫⁻ t, f (t,y) ^ (2:ℝ) ∂time s) ^ (1/2:ℝ)

/-- The five extended seminorms `S`, `Q`, `‖·‖₂`, `‖·‖₄` and `‖·‖_∞`. -/
inductive ChartNorm
  | S | Q | two | four | top

namespace ChartNorm

/-- The value of a seminorm on `[0,s] × ℝ²` with the density w. -/
def eval (s : ℝ) (w : ℝ × X → ℝ) : ChartNorm → (ℝ × X → ℝ≥0∞) → ℝ≥0∞
  | S, f => (∫⁻ y, timeSup s f y ^ (2:ℝ)) ^ (1/2:ℝ)
  | Q, f => essSup (timeSquare s f) volume
  | two, f => (∫⁻ z, f z ^ (2:ℝ) ∂weighted s w) ^ (1/2:ℝ)
  | four, f => (∫⁻ z, f z ^ (4:ℝ) ∂weighted s w) ^ (1/4:ℝ)
  | top, f => essSup f (weighted s w)

end ChartNorm

variable {s : ℝ} {w : ℝ × X → ℝ} {f g : ℝ × X → ℝ≥0∞}

theorem power_two {A : Type*} [MeasurableSpace A] (μ : Measure A) (f : A → ℝ≥0∞) :
    (∫⁻ x, f x ^ (2:ℝ) ∂μ) ^ (1/2:ℝ) = eLpNorm f 2 μ := by
  rw [extended_norm_finite f μ (by norm_num)]
  norm_num

theorem power_four {A : Type*} [MeasurableSpace A] (μ : Measure A) (f : A → ℝ≥0∞) :
    (∫⁻ x, f x ^ (4:ℝ) ∂μ) ^ (1/4:ℝ) = eLpNorm f 4 μ := by
  rw [extended_norm_finite f μ (by norm_num)]
  norm_num

theorem timeSquare_eq (f : ℝ × X → ℝ≥0∞) (y : X) :
    timeSquare s f y = eLpNorm (fun t => f (t,y)) 2 (time s) := power_two _ _

/-- The time supremum is a Borel function of y. -/
theorem measurable_timeSup (hf : Measurable f) : Measurable (timeSup s f) := by
  refine measurable_of_Ioi fun r => ?_
  have h : MeasurableSet {z : X × ℝ | r < f z.swap} :=
    measurableSet_lt measurable_const (hf.comp measurable_swap)
  have he : timeSup s f ⁻¹' Ioi r =
      {y | 0 < time s (Prod.mk y ⁻¹' {z : X × ℝ | r < f z.swap})} :=
    Set.ext fun y => Cartan.Mixed.upper_ray (time s) (fun t => f (t,y)) r
  rw [he]
  exact measurableSet_lt measurable_const (measurable_measure_prodMk_left h)

/-- The time square norm is a Borel function of y. -/
theorem measurable_timeSquare (hf : Measurable f) : Measurable (timeSquare s f) :=
  (((hf.comp measurable_swap).pow_const (2:ℝ)).lintegral_prod_right' (ν := time s)).pow_const _

/-- Lebesgue null sets of the slab have null time sections. -/
theorem ae_sections {p : ℝ × X → Prop} (h : ∀ᵐ z ∂slab s, p z) :
    ∀ᵐ y : X, ∀ᵐ t ∂time s, p (t,y) := by
  have hh : ∀ᵐ z ∂(volume : Measure X).prod (time s), p z.swap :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae h
  exact Measure.ae_ae_of_ae_prod hh

theorem ae_weighted {p : ℝ × X → Prop} (h : ∀ᵐ z ∂slab s, p z) : ∀ᵐ z ∂weighted s w, p z :=
  (withDensity_absolutelyContinuous (slab s) _).ae_le h

namespace ChartNorm

variable (N : ChartNorm)

/-- The seminorms are monotone, for functions ordered almost everywhere on the chart. -/
theorem mono_ae (h : ∀ᵐ z ∂slab s, f z ≤ g z) : N.eval s w f ≤ N.eval s w g := by
  cases N with
  | S =>
    refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (by norm_num)
    filter_upwards [ae_sections h] with y hy
    exact ENNReal.rpow_le_rpow (essSup_mono_ae hy) (by norm_num)
  | Q =>
    refine essSup_mono_ae ?_
    filter_upwards [ae_sections h] with y hy
    refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (by norm_num)
    exact hy.mono fun t ht => ENNReal.rpow_le_rpow ht (by norm_num)
  | two =>
    refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (by norm_num)
    exact (ae_weighted h).mono fun t ht => ENNReal.rpow_le_rpow ht (by norm_num)
  | four =>
    refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (by norm_num)
    exact (ae_weighted h).mono fun t ht => ENNReal.rpow_le_rpow ht (by norm_num)
  | top => exact essSup_mono_ae (ae_weighted h)

theorem ae_chart {p : ℝ × X → Prop} (h : ∀ z ∈ Icc 0 s ×ˢ univ, p z) : ∀ᵐ z ∂slab s, p z := by
  have hs : MeasurableSet (Icc 0 s ×ˢ (univ : Set X)) := measurableSet_Icc.prod .univ
  have he : slab s = (volume : Measure (ℝ × X)).restrict (Icc 0 s ×ˢ univ) := by
    change _ = (volume.prod volume).restrict (Icc 0 s ×ˢ (univ : Set X))
    rw [← Measure.prod_restrict,Measure.restrict_univ]
    rfl
  rw [he]
  exact (ae_restrict_mem hs).mono h

/-- The seminorms are monotone. -/
theorem mono (h : ∀ z ∈ Icc 0 s ×ˢ univ, f z ≤ g z) : N.eval s w f ≤ N.eval s w g :=
  N.mono_ae (ae_chart h)

/-- The seminorms depend on the class of the function for `dt dy` alone. -/
theorem congr (h : f =ᵐ[slab s] g) : N.eval s w f = N.eval s w g :=
  le_antisymm (N.mono_ae h.le) (N.mono_ae h.symm.le)

/-- The seminorms are subadditive. -/
theorem add_le (hf : Measurable f) (hg : Measurable g) :
    N.eval s w (f + g) ≤ N.eval s w f + N.eval s w g := by
  have h2 (y : X) : timeSquare s (f + g) y ≤ timeSquare s f y + timeSquare s g y := by
    simp only [timeSquare_eq]
    exact eLpNorm_add_le (hf.comp measurable_prodMk_right).aestronglyMeasurable
      (hg.comp measurable_prodMk_right).aestronglyMeasurable (by norm_num)
  cases N with
  | S =>
    simp only [eval,power_two]
    refine (eLpNorm_mono_enorm fun y => ?_).trans (eLpNorm_add_le
      (measurable_timeSup hf).aestronglyMeasurable (measurable_timeSup hg).aestronglyMeasurable
        (by norm_num))
    exact ENNReal.essSup_add_le (fun t => f (t,y)) fun t => g (t,y)
  | Q => exact (essSup_mono_ae (.of_forall h2)).trans (ENNReal.essSup_add_le _ _)
  | two =>
    simp only [eval,power_two]
    exact eLpNorm_add_le hf.aestronglyMeasurable hg.aestronglyMeasurable (by norm_num)
  | four =>
    simp only [eval,power_four]
    exact eLpNorm_add_le hf.aestronglyMeasurable hg.aestronglyMeasurable (by norm_num)
  | top => exact ENNReal.essSup_add_le _ _

/-- The seminorms are homogeneous for finite nonnegative multipliers, with `0·∞ = 0`. -/
theorem smul (c : ℝ≥0) (hf : Measurable f) :
    N.eval s w (fun z => c * f z) = c * N.eval s w f := by
  have h2 (y : X) : timeSquare s (fun z => c * f z) y = c * timeSquare s f y := by
    simp only [timeSquare_eq]
    exact extended_norm_scale (hf.comp measurable_prodMk_right).aemeasurable _ _
  cases N with
  | S =>
    simp only [eval,power_two]
    have h (y : X) : timeSup s (fun z => c * f z) y = c * timeSup s f y :=
      ENNReal.essSup_const_mul
    rw [show timeSup s (fun z => c * f z) = fun y => c * timeSup s f y from funext h]
    exact extended_norm_scale (measurable_timeSup hf).aemeasurable _ _
  | Q =>
    simp only [eval]
    rw [show timeSquare s (fun z => c * f z) = fun y => c * timeSquare s f y from funext h2]
    exact ENNReal.essSup_const_mul
  | two =>
    simp only [eval,power_two]
    exact extended_norm_scale hf.aemeasurable _ _
  | four =>
    simp only [eval,power_four]
    exact extended_norm_scale hf.aemeasurable _ _
  | top => exact ENNReal.essSup_const_mul

theorem zero : N.eval s w (fun _ => 0) = 0 := by
  have h := N.smul (s := s) (w := w) 0 (measurable_const (a := (0:ℝ≥0∞)))
  simpa using h

section Fields

variable {E : Type*} [NormedAddCommGroup E]

/-- For the length of a field, `S` is its norm in `L²_y L^∞_t`. -/
theorem S_field (u : ℝ × X → E) : S.eval s w (fun z => ‖u z‖ₑ) = Sharp.xt s 2 ⊤ u := by
  simp only [eval,power_two]
  exact congrArg (fun v : X → ℝ≥0∞ => eLpNorm v 2 volume)
    (funext fun y => (eLpNorm_exponent_top (f := fun t => u (t,y)) (μ := time s)).symm)

/-- For the length of a field, `Q` is its norm in `L^∞_y L²_t`. -/
theorem Q_field (u : ℝ × X → E) : Q.eval s w (fun z => ‖u z‖ₑ) = Sharp.Q s u := by
  simp only [eval,Sharp.Q,Sharp.xt,extended_norm_top]
  refine congrArg (fun v : X → ℝ≥0∞ => essSup v volume) (funext fun y => ?_)
  rw [timeSquare_eq]
  exact eLpNorm_enorm _

end Fields

end ChartNorm
end Curvature.Optical.AngularGeometry

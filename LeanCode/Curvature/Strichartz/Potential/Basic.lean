import Curvature.Strichartz.Maximal.Conventions

/-!
# Unnormalized Euclidean Riesz potentials

For `st:strichartz-abs-a:riesz-potential`, the absolute potential is
extended valued, while the complex integral is the total Bochner
integral. It is zero on every divergent section. Equality almost
everywhere in the input gives pointwise equality of both outputs.
-/

open Filter MeasureTheory Metric Set Module
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Strichartz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (α : ℝ) {f g : E → ℂ}

open scoped Classical in
def kernel (z : E) : ℝ := if z = 0 then 0 else ‖z‖ ^ (α - finrank ℝ E)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem kernel_zero : kernel α (0 : E) = 0 := if_pos rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem kernel_away {z : E} (hz : z ≠ 0) : kernel α z = ‖z‖ ^ (α - finrank ℝ E) :=
  if_neg hz

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem kernel_nonneg (z : E) : 0 ≤ kernel α z := by
  unfold kernel
  split
  · exact le_rfl
  exact Real.rpow_nonneg (norm_nonneg _) _

theorem kernel_measurable : Measurable (kernel α : E → ℝ) :=
  Measurable.ite (measurableSet_singleton _) measurable_const (measurable_norm.pow_const _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem kernel_continuous : ContinuousOn (kernel α : E → ℝ) {0}ᶜ := by
  refine ContinuousOn.congr (f := fun z : E => ‖z‖ ^ (α - finrank ℝ E)) ?_
    (fun z hz => kernel_away α hz)
  intro z hz
  exact ((Real.continuousAt_rpow_const _ _ (Or.inl (norm_ne_zero_iff.mpr hz))).comp
    continuous_norm.continuousAt).continuousWithinAt

def sectionValue (f : E → ℂ) (x y : E) := (kernel α (x-y) : ℂ) * f y

def absolute (f : E → ℂ) (x : E) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (kernel α (x-y)) * ‖f y‖ₑ

def potential (f : E → ℂ) (x : E) : ℂ := ∫ y, sectionValue α f x y

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem section_enorm (f : E → ℂ) (x y : E) :
    ‖sectionValue α f x y‖ₑ = ENNReal.ofReal (kernel α (x-y)) * ‖f y‖ₑ := by
  rw [sectionValue,enorm_mul,← ofReal_norm,Complex.norm_real,Real.norm_of_nonneg (kernel_nonneg _ _)]

theorem section_measurable (hf : Measurable f) :
    Measurable (Function.uncurry (sectionValue α f)) :=
  ((kernel_measurable α).comp (measurable_fst.sub measurable_snd)).complex_ofReal.mul
    (hf.comp measurable_snd)

theorem absolute_measurable (hf : Measurable f) : Measurable (absolute α f) :=
  (((kernel_measurable α).comp (measurable_fst.sub measurable_snd)).ennreal_ofReal.mul
    (hf.comp measurable_snd).enorm).lintegral_prod_right'

theorem potential_measurable (hf : Measurable f) : Measurable (potential α f) :=
  ((section_measurable α hf).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem absolute_eq (f : E → ℂ) (x : E) :
    absolute α f x = ∫⁻ y, ‖sectionValue α f x y‖ₑ :=
  (lintegral_congr (section_enorm α f x)).symm

theorem integral_iff (hf : Measurable f) (x : E) :
    Integrable (sectionValue α f x) volume ↔ absolute α f x < ⊤ := by
  have hm : Measurable (sectionValue α f x) :=
    (section_measurable α hf).comp (measurable_const.prodMk measurable_id)
  rw [absolute_eq,← hasFiniteIntegral_iff_enorm]
  exact ⟨fun h => h.2,fun h => ⟨hm.aestronglyMeasurable,h⟩⟩

theorem divergent {x : E} (hx : absolute α f x = ⊤) : potential α f x = 0 := by
  rw [absolute_eq] at hx
  exact integral_undef fun hi => (hasFiniteIntegral_iff_enorm.mp hi.2).ne hx

theorem potential_le (f : E → ℂ) (x : E) :
    ‖potential α f x‖ₑ ≤ absolute α f x :=
  (enorm_integral_le_lintegral_enorm _).trans_eq (absolute_eq α f x).symm

theorem absolute_congr (he : f =ᵐ[volume] g) : absolute α f = absolute α g := by
  funext x
  exact lintegral_congr_ae (he.mono fun y hy => by simp only [hy])

theorem potential_congr (he : f =ᵐ[volume] g) : potential α f = potential α g := by
  funext x
  exact integral_congr_ae (he.mono fun y hy => by rw [sectionValue,sectionValue,hy])

end Curvature.Strichartz


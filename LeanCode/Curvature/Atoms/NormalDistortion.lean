import Curvature.LinearAlgebra.Determinant
import Curvature.Analysis.IntervalSubstitution
import Curvature.Sobolev.ThreeSmooth
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Calculus and integral facts for distortion along the normal

Remark 36.5 (`st:strategyoftheproof:normal-distortion:background`).

* (1) also uses `IntervalSubstitution` for the inverse density.
* (2) uses `Sobolev.sobolev_three_smooth`, (3) uses `Coarea.Polar`.
* (4) uses `Coarea.product_borel`, `Weighted.positive_open`,
  `Elliptic.CZ.tonelli_right`, `Elliptic.CZ.tonelli_left`, `Fourier.tonelli`,
  `Wave.product_integrals`, `Coarea.countable_integral`, `fatou_extended`,
  `Wave.dominated_integral_seq`, `Heat.holder`, `holder_finset_prod` and
  `eLpNorm_restrict_le_of_le`.
* (5) uses `Optical.compact_extrema` on nonempty compact sets.
* (6) uses `CoordinateProducts.local_calculus`, `GeometryBackground.chain`,
  `CollarBackground.log_derivative`, `ArraySlot` and `Coarea.interval_within`.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real Topology Matrix.Norms.Elementwise

namespace Curvature.Atoms.NormalDistortion

theorem log_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : ℝ → Matrix ι ι ℝ} {D : Matrix ι ι ℝ} {t : ℝ}
    (hd : HasDerivAt G D t) (hp : (G t).PosDef) :
    HasDerivAt (fun s => Real.log (G s).det) ((G t)⁻¹ * D).trace t ∧
    HasDerivAt (fun s => Real.log √(G s).det) ((1/2) * ((G t)⁻¹ * D).trace) t := by
  have H := (hasDerivAt_log_abs_det hd hp.det_pos.ne').2
  simp only [Real.log_abs] at H
  refine ⟨H,?_⟩
  rw [one_div,inv_mul_eq_div]
  apply (H.div_const 2).congr_of_eventuallyEq
  have hc := (hasDerivAt_det hd hp.det_pos.ne').continuousAt
  filter_upwards [hc.eventually (lt_mem_nhds hp.det_pos)] with s hs
  exact Real.log_sqrt hs.le

theorem substitution {A : Set ℝ} {v d : ℝ → ℝ} (hA : MeasurableSet A)
    (hi : InjOn v A) (hd : ∀ t ∈ A, HasDerivWithinAt v (d t) A t) (h : ℝ → ℝ≥0∞) :
    (∫⁻ y in v '' A, h y) = ∫⁻ t in A, ENNReal.ofReal |d t| * h (v t) :=
  lintegral_image_eq_lintegral_abs_deriv_mul hA hd hi h

theorem sobolev_constant : 1 < Sobolev.S₃ := by
  rw [Sobolev.S₃,lt_div_iff₀ (by positivity)]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

variable {X Y E F : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedAddCommGroup F] {ν : Measure Y}

theorem continuous_comp {f : X → E} {g : E → F} (hf : StronglyMeasurable f)
    (hg : Continuous g) : StronglyMeasurable (g ∘ f) :=
  hg.comp_stronglyMeasurable hf

variable [NormedSpace ℝ E]

/-- Joint measurability suffices even where the inner integral is defined
by the default value for nonintegrable sections. -/
theorem measurable_sections [SFinite ν] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] {h : X × Y → E} (hh : Measurable h) :
    Measurable (fun x => ∫ y, h (x,y) ∂ν) :=
  hh.stronglyMeasurable.integral_prod_right'.measurable

omit [MeasurableSpace X] in
/-- This covers complex coordinates as real-linear projections. -/
theorem coordinate [CompleteSpace E] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) {h : X × Y → E} {x : X} (hh : Integrable (fun y => h (x,y)) ν) :
    (∫ y, L (h (x,y)) ∂ν) = L (∫ y, h (x,y) ∂ν) :=
  L.integral_comp_comm hh

omit [NormedSpace ℝ E] in
theorem compact_integrable [TopologicalSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] {K : Set X} (hc : IsCompact K)
    (hm : MeasurableSet K) {h : X → E} (hh : ContinuousOn h K) : IntegrableOn h K μ :=
  hh.integrableOn_compact' hc hm

omit [NormedSpace ℝ E] in
theorem compact_bound {Z : Type*} [TopologicalSpace Z] {K : Set Z} (hc : IsCompact K)
    {h : Z → E} (hh : ContinuousOn h K) : ∃ C, ∀ x ∈ K, ‖h x‖ ≤ C :=
  hc.exists_bound_of_continuousOn hh

theorem array_norms [InnerProductSpace ℝ F] (u v : F) :
    |inner ℝ u v| ≤ ‖u‖ * ‖v‖ ∧ ‖u + v‖ ≤ ‖u‖ + ‖v‖ :=
  ⟨abs_real_inner_le_norm u v,norm_add_le u v⟩

end Curvature.Atoms.NormalDistortion

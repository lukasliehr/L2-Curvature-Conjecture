import Curvature.Aggregation.TensorCoarea.Main
import Curvature.Harmonic.Laplacian

/-!
# The null lapse is a Borel function

For `st:active-error:assembled:coarea`. On a slab whose phase is jointly continuous and smooth along
the slices, `b = |∇u|⁻¹` is a Borel function of the time, the point and the angle. In a chart
`b⁻²` is the square of the slice differential in the dual metric. The metric coefficients are
continuous, and the differential is a limit of difference quotients of a Borel function. Hence the
powers of `b` and `β = b - 1` may enter the amplitudes of the oscillatory integrals.
-/

open Filter Set Module Manifold IsManifold MeasureTheory
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Aggregation.AssembledError

open Angular (Sphere)
open Atlas (coefficients coefficients_apply vectorCoords vectorCoords_apply)
open Harmonic (gradient_coords gradient_pairing_chart)
open TensorCoarea

section Derivative

variable {Y Z X : Type*} [MeasurableSpace Y] [MeasurableSpace Z] [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] {F : Y × X → ℝ}

/-- The partial differential of a Borel function is Borel on every Borel family of points at which
it exists. -/
theorem borel_differential (hF : Measurable F) {y : Z → Y} {x : Z → X} (hy : Measurable y)
    (hx : Measurable x) (hd : ∀ z, DifferentiableAt ℝ (fun w => F (y z,w)) (x z)) :
    StronglyMeasurable fun z => fderiv ℝ (fun w => F (y z,w)) (x z) := by
  letI := FiniteDimensional.proper_real X
  have h₁ (v : X) : Measurable fun z => fderiv ℝ (fun w => F (y z,w)) (x z) v := by
    refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) z =>
      (n:ℝ) • (F (y z,x z + (n:ℝ)⁻¹ • v) - F (y z,x z))) (fun n => ?_) ?_
    · exact ((hF.comp (hy.prodMk (hx.add_const _))).sub (hF.comp (hy.prodMk hx))).const_mul (n:ℝ)
    · refine tendsto_pi_nhds.mpr fun z => (hd z).hasFDerivAt.lim v ?_
      simpa using tendsto_natCast_atTop_atTop (R := ℝ)
  let e := finBasis ℝ X
  have h₂ : (fun z => fderiv ℝ (fun w => F (y z,w)) (x z)) = fun z =>
      ∑ i, fderiv ℝ (fun w => F (y z,w)) (x z) (e i) • (e.coord i).toContinuousLinearMap := by
    funext z
    refine ContinuousLinearMap.ext fun v => ?_
    rw [sum_apply]
    conv_lhs => rw [← e.sum_repr v,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]
    rfl
  rw [h₂]
  exact Finset.stronglyMeasurable_fun_sum _ fun i _ =>
    (h₁ (e i)).stronglyMeasurable.smul stronglyMeasurable_const

end Derivative

variable {K : Set ℝ} {X M : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [TopologicalSpace M] [ChartedSpace X M] [IsManifold 𝓘(ℝ,X) ∞ M]
    (D : LevelSlab K X M) {χ : OpenPartialHomeomorph M X}

/-- The phase in a chart. -/
def chartPhase (χ : OpenPartialHomeomorph M X) (q : (ℝ × Sphere) × X) : ℝ :=
  {q : (ℝ × Sphere) × X | q.1.1 ∈ K ∧ q.2 ∈ χ.target}.indicator
    (fun q => D.u (q.1.1,χ.symm q.2,q.1.2)) q

omit [IsManifold 𝓘(ℝ,X) ∞ M] in
theorem chartPhase_measurable [MeasurableSpace X] [BorelSpace X] :
    Measurable (chartPhase D χ) := by
  classical
  unfold chartPhase
  have hS : MeasurableSet {q : (ℝ × Sphere) × X | q.1.1 ∈ K ∧ q.2 ∈ χ.target} :=
    (measurable_fst.fst D.time).inter (measurable_snd χ.open_target.measurableSet)
  have hc : ContinuousOn (fun q : (ℝ × Sphere) × X => D.u (q.1.1,χ.symm q.2,q.1.2))
      {q : (ℝ × Sphere) × X | q.1.1 ∈ K ∧ q.2 ∈ χ.target} :=
    D.continuous_u.comp (continuous_fst.fst.continuousOn.prodMk
      ((χ.continuousOn_symm.comp continuousOn_snd fun q hq => hq.2).prodMk
        continuous_fst.snd.continuousOn)) fun q hq => ⟨hq.1,mem_univ _⟩
  have h : ({q : (ℝ × Sphere) × X | q.1.1 ∈ K ∧ q.2 ∈ χ.target}.indicator
      fun q => D.u (q.1.1,χ.symm q.2,q.1.2)) = _ := (piecewise_eq_indicator).symm
  exact h ▸ hc.measurable_piecewise continuousOn_const hS

omit [IsManifold 𝓘(ℝ,X) ∞ M] in
theorem chartPhase_eventually {t : ℝ} (ht : t ∈ K) {y : X} (hy : y ∈ χ.target) (θ : Sphere) :
    (fun w => chartPhase D χ ((t,θ),w)) =ᶠ[𝓝 y] (fun x => D.u (t,x,θ)) ∘ χ.symm := by
  filter_upwards [χ.open_target.mem_nhds hy] with w hw
  exact indicator_of_mem (show ((t,θ),w) ∈ {q : (ℝ × Sphere) × X | q.1.1 ∈ K ∧ q.2 ∈ χ.target}
    from ⟨ht,hw⟩) _

/-- The null lapse in a chart, from the slice differential and the inverse metric. -/
theorem lapse_chart (hχ : χ ∈ maximalAtlas 𝓘(ℝ,X) ∞ M) {t : ℝ} (ht : t ∈ K) {x : M}
    (hx : x ∈ χ.source) (θ : Sphere) :
    DifferentiableAt ℝ (fun w => chartPhase D χ ((t,θ),w)) (χ x) ∧ D.b (t,x) θ =
      (√(fderiv ℝ (fun w => chartPhase D χ ((t,θ),w)) (χ x)
        ((coefficients χ (D.h t) (χ x)).inverse
          (fderiv ℝ (fun w => chartPhase D χ ((t,θ),w)) (χ x)))))⁻¹ := by
  have hu : MDifferentiableAt 𝓘(ℝ,X) 𝓘(ℝ,ℝ) (fun x => D.u (t,x,θ)) x :=
    (D.smooth_u t ht θ x).mdifferentiableAt (by simp)
  have he := chartPhase_eventually D ht (χ.map_source hx) θ
  have hs : MDifferentiableAt 𝓘(ℝ,X) 𝓘(ℝ,X) χ.symm (χ x) :=
    (contMDiffAt_symm_of_mem_maximalAtlas hχ (χ.map_source hx)).mdifferentiableAt (by simp)
  have hd : DifferentiableAt ℝ ((fun x => D.u (t,x,θ)) ∘ χ.symm) (χ x) :=
    mdifferentiableAt_iff_differentiableAt.mp
      (MDifferentiableAt.comp_of_eq (χ x) hu hs (χ.left_inv hx))
  refine ⟨hd.congr_of_eventuallyEq he,?_⟩
  rw [he.fderiv_eq]
  have hg := (D.riemannian t ht).toSmoothMetric
  rw [← gradient_coords hg hχ hx hu,← gradient_pairing_chart hg hχ hx hu,
    coefficients_apply hχ hx,vectorCoords_apply hχ hx,ContinuousLinearEquiv.symm_apply_apply]
  rfl

section Pieces

variable [MeasurableSpace X] [BorelSpace X]

/-- The inverse coefficients of the slice metrics are Borel in a chart. -/
theorem inverse_borel (hχ : χ ∈ maximalAtlas 𝓘(ℝ,X) ∞ M) :
    StronglyMeasurable fun q : ↥(K ×ˢ χ.target) =>
      (coefficients χ (D.h q.1.1) q.1.2).inverse := by
  have h₁ : ContinuousOn (fun q : ℝ × X => (coefficients χ (D.h q.1) q.2).inverse)
      (K ×ˢ χ.target) := fun q hq => by
    obtain ⟨T,hT⟩ :=
      ((D.riemannian q.1 hq.1).toSmoothMetric.chart_metric hχ).invertible _ hq.2
    have h₃ : ContinuousAt ContinuousLinearMap.inverse (coefficients χ (D.h q.1) q.2) := by
      rw [← hT]
      exact (contDiffAt_map_inverse (n := 0) T).continuousAt
    exact ContinuousAt.comp_continuousWithinAt (f := fun q : ℝ × X =>
      coefficients χ (D.h q.1) q.2) h₃ (D.continuous_h χ hχ q hq)
  exact h₁.restrict.stronglyMeasurable

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
/-- The reciprocal length of a differential in the inverse metric. -/
theorem square_borel {Z : Type*} [MeasurableSpace Z] {d : Z → X →L[ℝ] ℝ}
    {A : Z → (X →L[ℝ] ℝ) →L[ℝ] X} (hd : StronglyMeasurable d) (hA : StronglyMeasurable A) :
    Measurable fun z => (√(d z (A z (d z))))⁻¹ := by
  have hq : Continuous fun q : (X →L[ℝ] ℝ) × ((X →L[ℝ] ℝ) →L[ℝ] X) => q.1 (q.2 q.1) :=
    continuous_fst.clm_apply (continuous_snd.clm_apply continuous_fst)
  exact (Real.continuous_sqrt.measurable.comp
    (hq.comp_stronglyMeasurable (hd.prodMk hA)).measurable).inv

variable [MeasurableSpace M] [BorelSpace M]

/-- The null lapse is Borel over the domain of a chart. -/
theorem lapse_borel_chart (hχ : χ ∈ maximalAtlas 𝓘(ℝ,X) ∞ M) :
    Measurable fun z : {z : LevelSlab.Slab K M × Sphere | z.1.1.2 ∈ χ.source} =>
      D.b z.1.1 z.1.2 := by
  have h₀ : Measurable fun z : {z : LevelSlab.Slab K M × Sphere | z.1.1.2 ∈ χ.source} =>
      z.1.1.1 := measurable_subtype_coe.comp (measurable_fst.comp measurable_subtype_coe)
  have hx : Measurable fun z : {z : LevelSlab.Slab K M × Sphere | z.1.1.2 ∈ χ.source} =>
      χ z.1.1.1.2 := by
    have h₁ : Measurable fun x : χ.source => χ x := χ.continuousOn.restrict.measurable
    have h₂ : Measurable fun z : {z : LevelSlab.Slab K M × Sphere | z.1.1.2 ∈ χ.source} =>
        (⟨z.1.1.1.2,z.2⟩ : χ.source) := h₀.snd.subtype_mk
    exact h₁.comp h₂
  have ht : Measurable fun z : {z : LevelSlab.Slab K M × Sphere | z.1.1.2 ∈ χ.source} =>
      (z.1.1.1.1,z.1.2) := h₀.fst.prodMk (measurable_snd.comp measurable_subtype_coe)
  have hd := borel_differential (chartPhase_measurable D (χ := χ)) ht hx fun z =>
    (lapse_chart D hχ z.1.1.2.1 z.2 z.1.2).1
  have h₃ : Measurable fun z : {z : LevelSlab.Slab K M × Sphere | z.1.1.2 ∈ χ.source} =>
      (⟨(z.1.1.1.1,χ z.1.1.1.2),z.1.1.2.1,χ.map_source z.2⟩ : ↥(K ×ˢ χ.target)) :=
    (h₀.fst.prodMk hx).subtype_mk
  refine (congrArg Measurable (funext fun z => ?_)).mpr
    (square_borel hd ((inverse_borel D hχ).comp_measurable h₃))
  exact (lapse_chart D hχ z.1.1.2.1 z.2 z.1.2).2

end Pieces

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

/-- The null lapse is jointly Borel on the slab times the sphere. -/
theorem lapse_borel :
    Measurable fun z : LevelSlab.Slab K M × Sphere => D.b z.1 z.2 := by
  letI : MeasurableSpace X := borel X
  letI : BorelSpace X := ⟨rfl⟩
  obtain ⟨S,hS,hc⟩ := TopologicalSpace.countable_cover_nhds
    fun x : M => (chartAt X x).open_source.mem_nhds (mem_chart_source X x)
  haveI := hS.to_subtype
  refine Hilbert.Sections.measurable_cover
    (fun y : S => {z : LevelSlab.Slab K M × Sphere | z.1.1.2 ∈ (chartAt X y.1).source}) (fun y =>
      (measurable_snd.comp (measurable_subtype_coe.comp measurable_fst))
        (chartAt X y.1).open_source.measurableSet) (fun z => ?_)
    fun y => lapse_borel_chart D (chart_mem_maximalAtlas _)
  have h : z.1.1.2 ∈ ⋃ y ∈ S, (chartAt X y).source := by
    rw [hc]
    exact mem_univ _
  obtain ⟨y,hy,hz⟩ := mem_iUnion₂.mp h
  exact ⟨⟨y,hy⟩,hz⟩

end Curvature.Aggregation.AssembledError

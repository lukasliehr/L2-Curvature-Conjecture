import Curvature.Aggregation.TensorCoarea.LevelKernel

/-!
# Coarea on the slices and on the whole slab

Lemma `st:fm136-5:tensor-coarea`, the geometry. A slab is `K × Σ` for a Borel set of times, in
particular `[0,S] × Σ` with `0 ≤ S`, with Riemannian slice metrics, a lapse and a function
`u(t,x,ω)` with nonzero slice differentials. There is no eikonal equation. Of the smoothness within
the slab one needs the continuity in all variables and the spatial smoothness at each time, also
at the caps. At a fixed angle the level measures are jointly measurable in the time and the level,
so the coarea formula on the slices integrates over the times by Tonelli's theorem.
-/

open Filter Set Module Manifold IsManifold MeasureTheory ProbabilityTheory
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.Aggregation.TensorCoarea

open Angular (Sphere)
open Atlas (coefficients)
open Coarea (RegularLevel)
open Optical.PhaseSlab (lift lift_of_mem Bump measurable_lift lift_support lift_finite exists_kernel
  measurable_section measurable_extension)

/-- Slice metrics `g_t`, a lapse `n` and a function `u(t,x,ω)` on `K × Σ × 𝕊²` for a three-manifold
Σ without boundary and a Borel set `K` of times. The differential of `u` along the slices has no
zeros. The values at other times are irrelevant. -/
structure LevelSlab (K : Set ℝ) (X M : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [TopologicalSpace M] [ChartedSpace X M] where
  dimension : finrank ℝ X = 3
  time : MeasurableSet K
  n : ℝ × M → ℝ
  h : ℝ → BilinearField 𝓘(ℝ,X) M
  u : ℝ × M × Sphere → ℝ
  riemannian : ∀ t ∈ K, IsRiemannian 𝓘(ℝ,X) (h t)
  continuous_n : ContinuousOn n (K ×ˢ univ)
  continuous_h : ∀ χ ∈ maximalAtlas 𝓘(ℝ,X) ∞ M,
    ContinuousOn (fun z : ℝ × X => coefficients χ (h z.1) z.2) (K ×ˢ χ.target)
  continuous_u : ContinuousOn u (K ×ˢ univ)
  smooth_u : ∀ t ∈ K, ∀ θ, ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ fun x => u (t,x,θ)
  regular : ∀ t ∈ K, ∀ x θ, mvfderiv 𝓘(ℝ,X) (fun y => u (t,y,θ)) x ≠ 0

namespace LevelSlab

variable {K : Set ℝ} {X M : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [TopologicalSpace M] [ChartedSpace X M] (D : LevelSlab K X M)

/-- The coarea factor `b_ω = |∇u_ω|⁻¹` for the slice gradient. -/
def b (p : ℝ × M) (θ : Sphere) : ℝ :=
  Initial.LocalLevels.lapse (D.h p.1) (fun x => D.u (p.1,x,θ)) p.2

variable {t : ℝ} [IsManifold 𝓘(ℝ,X) ∞ M]

omit [IsManifold 𝓘(ℝ,X) ∞ M] in
theorem level (θ : Sphere) (t : ℝ) (ht : t ∈ K) :
    RegularLevel (D.h t) univ (fun x => D.u (t,x,θ)) where
  dimension := by rw [D.dimension]; norm_num
  metric := D.riemannian t ht
  open_set := isOpen_univ
  smooth := (D.smooth_u t ht θ).contMDiffOn
  regular x _ := D.regular t ht x θ

theorem b_pos (ht : t ∈ K) (x : M) (θ : Sphere) : 0 < D.b (t,x) θ :=
  (D.level θ t ht).lapse_pos (mem_univ x)

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

omit [SecondCountableTopology M] in
theorem b_measurable (ht : t ∈ K) (θ : Sphere) : Measurable fun x => D.b (t,x) θ :=
  (continuousOn_univ.mp (D.level θ t ht).smooth_lapse.continuousOn).measurable

/-! ### Volumes -/

section Volume

variable [MeasurableSpace X] [BorelSpace X]

open Classical in
/-- The slice volume `dμ_t` of the metric `g_t`, zero at times outside the slab. -/
def sliceVolume (t : ℝ) : Measure M :=
  if ht : t ∈ K then (D.riemannian t ht).toSmoothMetric.volumeMeasure (stdOrthonormalBasis ℝ X)
    else 0

theorem sliceVolume_eq (ht : t ∈ K) : D.sliceVolume t =
    (D.riemannian t ht).toSmoothMetric.volumeMeasure (stdOrthonormalBasis ℝ X) := dif_pos ht

theorem sliceVolume_outside (ht : t ∉ K) : D.sliceVolume t = 0 := dif_neg ht

theorem sliceVolume_compact (t : ℝ) {C : Set M} (hC : IsCompact C) : D.sliceVolume t C < ⊤ := by
  by_cases ht : t ∈ K
  · rw [D.sliceVolume_eq ht]
    exact ((D.riemannian t ht).toSmoothMetric.volumeMeasure_properties _).2.1 C hC
  · rw [D.sliceVolume_outside ht]
    exact ENNReal.zero_lt_top

instance (t : ℝ) : SigmaFinite (D.sliceVolume t) := by
  by_cases ht : t ∈ K
  · rw [D.sliceVolume_eq ht]
    exact ((D.riemannian t ht).toSmoothMetric.volumeMeasure_properties _).2.2
  · rw [D.sliceVolume_outside ht]
    infer_instance

/-- The volume density in a chart. -/
def density (χ : OpenPartialHomeomorph M X) (z : ℝ × X) : ℝ :=
  metricDensity (stdOrthonormalBasis ℝ X) (coefficients χ (D.h z.1) z.2)

/-- The slice volume in a chart. -/
theorem lintegral_chart {χ : OpenPartialHomeomorph M X} (hχ : χ ∈ maximalAtlas 𝓘(ℝ,X) ∞ M)
    (ht : t ∈ K) {f : M → ℝ≥0∞} (hf : Measurable f) (hs : Function.support f ⊆ χ.source) :
    ∫⁻ x, f x ∂D.sliceVolume t =
      ∫⁻ y in χ.target, f (χ.symm y) * ENNReal.ofReal (D.density χ (t,y)) := by
  rw [D.sliceVolume_eq ht,(D.riemannian t ht).toSmoothMetric.lintegral_volumeMeasure _
    (MetricCoordinates.fromAtlas hχ) hf hs]
  refine setLIntegral_congr_fun χ.open_target.measurableSet fun y hy => ?_
  exact congrArg (fun B => f (χ.symm y) * ENNReal.ofReal (metricDensity _ B))
    (MetricCoordinates.fromAtlas_form hχ (D.h t) hy)

theorem sliceVolume_bump {χ : OpenPartialHomeomorph M X} (hχ : χ ∈ maximalAtlas 𝓘(ℝ,X) ∞ M)
    {φ : X → ℝ} (hφ : Continuous φ) : Measurable fun t => ∫⁻ x, lift χ φ x ∂D.sliceVolume t := by
  let H (z : ℝ × X) : ℝ≥0∞ := ENNReal.ofReal (φ z.2) * ENNReal.ofReal (D.density χ z)
  have hd : ContinuousOn (D.density χ) (K ×ˢ χ.target) :=
    (metricDensity_continuous _).comp_continuousOn (D.continuous_h χ hχ)
  have hH : ContinuousOn H (K ×ˢ χ.target) := by
    have h1 : ContinuousOn (fun z : ℝ × X => φ z.2 * D.density χ z) (K ×ˢ χ.target) :=
      (hφ.comp continuous_snd).continuousOn.mul hd
    refine (ENNReal.continuous_ofReal.comp_continuousOn h1).congr fun z _ => ?_
    exact (ENNReal.ofReal_mul' (Real.sqrt_nonneg _)).symm
  have hS : MeasurableSet (K ×ˢ χ.target) := D.time.prod χ.open_target.measurableSet
  refine measurable_section (measurable_extension hS hH) fun t => ?_
  by_cases ht : t ∈ K
  · rw [D.lintegral_chart hχ ht (measurable_lift χ hφ) (lift_support φ),
      ← lintegral_indicator χ.open_target.measurableSet]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ χ.target
    · rw [indicator_of_mem hy,indicator_of_mem (show (t,y) ∈ K ×ˢ χ.target from ⟨ht,hy⟩),
        lift_of_mem (χ.map_target hy),χ.right_inv hy]
    · rw [indicator_of_notMem hy,
        indicator_of_notMem fun h : (t,y) ∈ K ×ˢ χ.target => hy h.2]
  · rw [D.sliceVolume_outside ht,lintegral_zero_measure]
    refine (lintegral_eq_zero_of_ae_eq_zero (.of_forall fun y => ?_)).symm
    exact indicator_of_notMem (fun h : (t,y) ∈ K ×ˢ χ.target => ht h.1) _

theorem exists_volumeKernel :
    ∃ κ : Kernel ℝ M, IsSFiniteKernel κ ∧ ∀ t, κ t = D.sliceVolume t :=
  exists_kernel (fun x _ hφ => D.sliceVolume_bump (chart_mem_maximalAtlas x) hφ.continuous)
    fun _ _ hφ t => lift_finite hφ fun _ hC => D.sliceVolume_compact t hC

/-- The slice volumes as a kernel of the time. -/
def volumeKernel : Kernel ℝ M :=
  ⟨D.sliceVolume,by
    obtain ⟨κ,-,hκ⟩ := D.exists_volumeKernel
    exact (funext hκ : (fun t => κ t) = _) ▸ κ.measurable⟩

@[simp] theorem volumeKernel_apply (t : ℝ) : D.volumeKernel t = D.sliceVolume t := rfl

instance : IsSFiniteKernel D.volumeKernel := by
  obtain ⟨κ,h,hκ⟩ := D.exists_volumeKernel
  have he : D.volumeKernel = κ := Kernel.ext fun t => (hκ t).symm
  exact he ▸ h

/-- The product measure `dV₀ = dt dμ_t` on the slab. -/
def flatVolume : Measure (ℝ × M) := (volume.restrict K) ⊗ₘ D.volumeKernel

/-- The spacetime volume `dV = n dV₀`. -/
def slabVolume : Measure (ℝ × M) :=
  D.flatVolume.withDensity fun p => ENNReal.ofReal ((K ×ˢ univ).indicator D.n p)

instance : SFinite D.flatVolume := by
  unfold flatVolume
  infer_instance

instance : SFinite D.slabVolume := by
  unfold slabVolume
  infer_instance

theorem lintegral_flatVolume {f : ℝ × M → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂D.flatVolume = ∫⁻ t in K, ∫⁻ x, f (t,x) ∂D.sliceVolume t :=
  Measure.lintegral_compProd hf

omit [IsManifold 𝓘(ℝ,X) ∞ M] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology M] in
theorem lapse_measurable :
    Measurable fun p => ENNReal.ofReal ((K ×ˢ (univ : Set M)).indicator D.n p) := by
  classical
  refine Measurable.ennreal_ofReal ?_
  rw [← piecewise_eq_indicator]
  exact D.continuous_n.measurable_piecewise continuousOn_const (D.time.prod .univ)

theorem lintegral_slabVolume {f : ℝ × M → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂D.slabVolume =
      ∫⁻ t in K, ∫⁻ x, ENNReal.ofReal (D.n (t,x)) * f (t,x) ∂D.sliceVolume t := by
  rw [slabVolume,lintegral_withDensity_eq_lintegral_mul _ D.lapse_measurable hf,
    D.lintegral_flatVolume (D.lapse_measurable.mul hf)]
  refine setLIntegral_congr_fun D.time fun t ht => lintegral_congr fun x => ?_
  exact congrArg (fun r => ENNReal.ofReal r * f (t,x))
    (indicator_of_mem (show (t,x) ∈ K ×ˢ (univ : Set M) from ⟨ht,mem_univ _⟩) _)

end Volume

end LevelSlab

end Curvature.Aggregation.TensorCoarea

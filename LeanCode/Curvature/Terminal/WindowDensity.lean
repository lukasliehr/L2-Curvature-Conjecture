import Curvature.Introduction.Development.AtlasCut
import Curvature.Introduction.Development.CurvatureContinuity.Labels
import Curvature.Measure.CoordinateDensity.Cartesian
import Curvature.Strategy.NormalGraph.DevelopmentSlab
import Curvature.Terminal.InitialCoordinates

/-!
# Maximal slab and fixed leaf density of the normal product

Lemma `st:fd198-1:window-density`. The initial normal interval of a smooth
development in Cartesian labels is a maximal slab. The leaf volumes are
independent of the time in the labels, since all leaves are maximal, so
every one is `√(det g(0)) dx`. The spacetime measure is `n dt dμ_t`, and a
restriction to `[0,S]` has the same properties with the restricted measures.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Terminal

open Harmonic (X volumeMeasure)
open Strategy.NormalGraph (SpaceData)
open Temporal (Leaf)
open TimeCut (Cut restricted leafCharts leafManifold leafDiffeomorph)

local notation "A₄" => 𝓡∂ 4
local notation "S₃" => 𝓘(ℝ,X)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

/-- The measure `√(det g₀) dx` in Cartesian labels. -/
def initialMeasure (g₀ : BilinearField S₃ X) : Measure X :=
  volume.withDensity fun x => ENNReal.ofReal √(components g₀ x).det

theorem initialMeasure_eq {g₀ : BilinearField S₃ X} (h : IsRiemannian S₃ g₀) :
    volumeMeasure h = initialMeasure g₀ := CoordinateDensity.volume_eq h

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] [T2Space M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M]
    {g₀ k₀ : BilinearField S₃ X} {H : SpaceData g₀ k₀}
    {J : Time.Forward} {g : BilinearField A₄ M} {t : M → ℝ} {ι : X → M} {F : ℝ × X → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S₃ ∞ (Leaf J.toDomain t s)]

local instance leafCountable (J : Time.Domain) (t : M → ℝ) (s : J) :
    SecondCountableTopology (Leaf J t s) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

/-- The maximal slab over `[0,a]` with its measures in Cartesian labels. -/
structure WindowDensity (d : Development H.datum A₄ J g t ι F) (a : ℝ) : Prop where
  /-- The clock, the manifold and the metric form a maximal slab. -/
  slab : MaximalSlab g J.toDomain t 0 a d.space.slab.orientation
  /-- The measure `d𝓜 = n dt dμ_t` on the spacetime. -/
  joint : slab.spaceVolume = (slab.slab.joint b₃).withDensity
    fun p => ENNReal.ofReal (lapse A₄ g t p)
  /-- The measure of each metric `g(s)` in the labels is `√(det g(0)) dx`. -/
  label (s : J) : volumeMeasure (d.product.riemannian d.space s) = initialMeasure g₀
  /-- The leaf maps carry `√(det g(0)) dx` to `dμ_s`. -/
  leaf (s : J) : MeasurePreserving (d.slice s) (initialMeasure g₀) (slab.volume s)
  /-- The spacetime measure in the labels is `n dt √(det g(0)) dx`. -/
  spacetime : slab.spaceVolume = (((volume.restrict (Icc 0 a)).prod (initialMeasure g₀)).map
    F).withDensity fun p => ENNReal.ofReal (lapse A₄ g t p)
  /-- The nonnegative integral in the labels. -/
  integral {f : M → ℝ≥0∞} (hf : Measurable f) : ∫⁻ p, f p ∂slab.spaceVolume =
    ∫⁻ s in Icc 0 a, ∫⁻ x, f (F (s,x)) * ENNReal.ofReal (lapse A₄ g t (F (s,x)))
      ∂initialMeasure g₀
  /-- Both caps have measure zero. -/
  caps : slab.spaceVolume (t ⁻¹' {0,a}) = 0

/-- The fields of one interval. -/
theorem density_fields {d : Development H.datum A₄ J g t ι F} (hd : d.Smooth) {a : ℝ}
    (hJ : J.carrier = Icc 0 a) : WindowDensity d a := by
  have h := Strategy.NormalGraph.development_maximal d hd hJ
  have P := Strategy.NormalGraph.development_product d hd hJ
  have hP : P.Maximal := d.mean_zero
  have hz : volumeMeasure (d.product.riemannian d.space ⟨0,J.zero⟩) = initialMeasure g₀ := by
    have he {u v : BilinearField S₃ X} (hu : IsRiemannian S₃ u) (hv : IsRiemannian S₃ v)
        (h : u = v) : volumeMeasure hu = volumeMeasure hv := by subst v; rfl
    exact (he _ H.metric d.initial_metric).trans (initialMeasure_eq H.metric)
  have hs (s : J) : volumeMeasure (d.product.riemannian d.space s) = initialMeasure g₀ :=
    (d.product.maximal_volume d.space d.mean_zero s ⟨0,J.zero⟩).trans hz
  have hi {f : M → ℝ≥0∞} (hf : Measurable f) : ∫⁻ p, f p ∂h.spaceVolume =
      ∫⁻ s in Icc 0 a, ∫⁻ x, f (F (s,x)) * ENNReal.ofReal (lapse A₄ g t (F (s,x)))
        ∂initialMeasure g₀ := by
    rw [← hJ,← hz]
    exact P.spacetime_integral (EuclideanSpace.basisFun (Fin 4) ℝ) b₃ hP ⟨0,J.zero⟩ hf
  refine ⟨h,h.slab.dV_eq_withDensity (EuclideanSpace.basisFun (Fin 4) ℝ) b₃,hs,
    fun s => ⟨(d.slice s).continuous.measurable,?_⟩,?_,hi,h.caps_null⟩
  · rw [← hs s]
    exact IsometricPullback.volume_pushforward (d.slice s) (d.product.riemannian d.space s)
      (d.space.slab.slice_metric s) (d.product.metric_pullback d.space s).symm b₃
  · rw [← hJ,← hz]
    exact P.spacetime_volume (EuclideanSpace.basisFun (Fin 4) ℝ) b₃ hP ⟨0,J.zero⟩

/-- **Lemma** `st:fd198-1:window-density`. The initial normal interval `[0,a]` of a smooth
admissible development in Cartesian labels is a maximal slab with `d𝓜 = n dt dμ_t` and
`dμ_t = √(det g(0)) dx`. The restriction to `[0,S]`, `0 < S ≤ a`, is again a smooth admissible
development of the same data, whose product, clock, metric and lapse are the restricted ones. It
has the same properties, and its leaf and spacetime measures are the restricted measures. -/
theorem window_density {d : Development H.datum A₄ J g t ι F} (hd : d.Smooth) (hA : d.Admissible)
    {a : ℝ} (hJ : J.carrier = Icc 0 a) :
    ∃ W : WindowDensity d a, ∀ {S : ℝ} (hS : 0 < S) (hSa : S ≤ a),
      let K := Restart.GraphSlab.interval hS
      let hK : K.carrier ⊆ J.carrier := (Icc_subset_Icc_right hSa).trans hJ.ge
      let C := TimeCut.restrict d.space (K := K.toDomain) hK
      letI := C.charts
      letI := C.manifold
      letI := leafCharts (t := t) (K := K.toDomain) (J := J.toDomain) hK
      letI := leafManifold (t := t) (K := K.toDomain) (J := J.toDomain) hK
      let d' : Development H.datum A₄ K (C.metric g) (restricted t K.toDomain) (d.cutInitial K)
        (d.product.restrict (K := K.toDomain) hK) := d.restrict (K := K) hK
      d'.Smooth ∧ d'.Admissible ∧ ∃ V : WindowDensity d' S,
        (∀ s ∈ Icc 0 S, ∀ x, (d.product.restrict (K := K.toDomain) hK (s,x)).val = F (s,x)) ∧
        (∀ p, lapse A₄ (C.metric g) (restricted t K.toDomain) p = lapse A₄ g t p.val) ∧
        (∀ s : K, MeasurePreserving (leafDiffeomorph (t := t) hK s) (V.slab.volume s)
          (W.slab.volume (K.inclusion hK s))) ∧
        MeasurePreserving Subtype.val V.slab.spaceVolume
          (W.slab.spaceVolume.restrict (t ⁻¹' Icc 0 S)) := by
  have W := density_fields hd hJ
  refine ⟨W,fun {S} hS hSa => ?_⟩
  intro K hK C
  letI := C.charts
  letI := C.manifold
  letI := leafCharts (t := t) (K := K.toDomain) (J := J.toDomain) hK
  letI := leafManifold (t := t) (K := K.toDomain) (J := J.toDomain) hK
  intro d'
  have hd' : d'.Smooth := d.smooth_restrict hK hd
  have V : WindowDensity d' S := density_fields hd' rfl
  have hv (s : ℝ) (hs : s ∈ Icc 0 S) (x : X) :
      (d.product.restrict (K := K.toDomain) hK (s,x)).val = F (s,x) :=
    d.product.restrict_val (K := K.toDomain) hK hs x
  have hl (p : Cut t K.toDomain) :
      lapse A₄ (C.metric g) (restricted t K.toDomain) p = lapse A₄ g t p.val :=
    C.lapse d.space.slab.metric d.space.slab.clock p
  have ht : Continuous t := d.space.slab.clock.continuous
  have hc : MeasurableSet (t ⁻¹' Icc 0 S) := (isClosed_Icc.preimage ht).measurableSet
  refine ⟨hd',hA.restrict hK,V,hv,hl,fun s => ?_,?_⟩
  · have hm : (leafDiffeomorph (t := t) hK s) ∘ d'.slice s = d.slice (K.inclusion hK s) :=
      funext fun x => Subtype.ext (hv s s.property x)
    refine ⟨(leafDiffeomorph (t := t) hK s).continuous.measurable,?_⟩
    rw [← (V.leaf s).map_eq,Measure.map_map
      (leafDiffeomorph (t := t) hK s).continuous.measurable (d'.slice s).continuous.measurable,hm]
    exact (W.leaf _).map_eq
  · refine ⟨measurable_subtype_coe,Measure.ext_of_lintegral _ fun f hf => ?_⟩
    refine (lintegral_map hf measurable_subtype_coe).trans
      ((V.integral (hf.comp measurable_subtype_coe)).trans ?_)
    rw [← lintegral_indicator hc,W.integral (hf.indicator hc)]
    have hi : (volume : Measure ℝ).restrict (Icc 0 S) =
        (volume.restrict (Icc 0 a)).restrict (Icc 0 S) := by
      rw [Measure.restrict_restrict measurableSet_Icc,
        inter_eq_left.mpr (Icc_subset_Icc_right hSa)]
    rw [hi,← lintegral_indicator measurableSet_Icc]
    refine setLIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    have hT (x : X) : t (F (s,x)) = s := d.product.level s (hJ.ge hs) x
    by_cases h : s ∈ Icc 0 S
    · rw [indicator_of_mem h]
      refine lintegral_congr fun x => ?_
      rw [indicator_of_mem (show F (s,x) ∈ t ⁻¹' Icc 0 S by rw [mem_preimage,hT]; exact h),hl,
        Function.comp_apply,hv s h x]
    · rw [indicator_of_notMem h]
      refine lintegral_zero.symm.trans (lintegral_congr fun x => ?_)
      rw [indicator_of_notMem (show F (s,x) ∉ t ⁻¹' Icc 0 S by rw [mem_preimage,hT]; exact h),
        zero_mul]

end Curvature.Terminal

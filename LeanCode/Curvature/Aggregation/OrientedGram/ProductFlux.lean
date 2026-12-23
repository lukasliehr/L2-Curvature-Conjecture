import Curvature.Aggregation.CapInputs.ProductVolume
import Curvature.Optical.Buffer.Angular.OrdinaryNormal
import Curvature.ProductSlab.Normal.Product
import Curvature.ProductSlab.Regions.Divergence
import Curvature.ProductSlab.Regions.Interval
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# The flux of a compactly supported current on `[0,S] × ℝ³`

For Lemma `st:p1-adjoint:identity`. On a normal slab `[0,S] × ℝ³` with an arbitrary smooth lapse and
arbitrary smooth slice metrics, a smooth vector field `Y` that vanishes off `[0,S] × K₀`, with `K₀`
compact, satisfies `∫ div Y dμ₄ = ∫ n dt(Y) dμ_S - ∫ n dt(Y) dμ_0`. In the global chart the density
`ρ = n √det g` gives `ρ div Y = ∂_a(ρ Y^a)`. Derivatives at the two faces are one-sided. The slices
need not be complete and there is no bound for the second fundamental form.
-/

open Filter Set Module Manifold IsManifold MeasureTheory
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Aggregation.OrientedGram

open Angular (Space)
open CapInputs (compact_volumes)
open Chart (traceL)
open NormalFoliation.OrientedVolume (timeFirst)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event)
open Optical.PhaseSlab (flatVolume flatVolume_compl flatVolume_restrict lapse_aemeasurable
  slabVolume sliceVolume sliceVolume_eq sliceVolume_outside smooth_continuousOn)
open Slab (side coord)

/-! ### The physical measures -/

section Measures

variable {J : Time.Domain} (D : NormalSlab J Space Space)

/-- The spacetime volume is carried by the slab. -/
theorem slabVolume_mem : ∀ᵐ q ∂slabVolume D, q.1 ∈ J.carrier := by
  have h : ∀ᵐ q ∂flatVolume D, q.1 ∈ J.carrier := by
    refine mem_of_superset (compl_mem_ae_iff.mpr (flatVolume_compl D)) fun q hq => ?_
    exact (not_not.mp hq).1
  exact (withDensity_absolutelyContinuous _ _).ae_le h

/-- The volume of a slice, as a measure on the slab, is carried by the slice. -/
theorem slice_mem {t : ℝ} (ht : t ∈ J.carrier) :
    ∀ᵐ q ∂(sliceVolume D t).map (Prod.mk t), q.1 ∈ J.carrier :=
  (ae_map_iff measurable_prodMk_left.aemeasurable
    (measurable_fst (PhaseSlab.carrier_measurable J))).mpr (.of_forall fun _ => ht)

instance slabVolume_sfinite : SFinite (slabVolume D) := by
  haveI := TransportCap.volume_sigmaFinite D
  infer_instance

instance slice_sfinite (t : ℝ) : SFinite ((sliceVolume D t).map (Prod.mk t)) := by
  haveI := (PhaseSlab.sliceVolume_properties D t).2.2
  infer_instance

end Measures

variable {S : ℝ} {hS : 0 < S} {D : NormalSlab (Time.Domain.closedInterval hS) Space Space}

/-- Integration for `dμ₄ = n dt dμ_t`. -/
theorem slab_iterated {F : Event → ℝ} (hF : Integrable F (slabVolume D)) :
    ∫ q, F q ∂slabVolume D =
      ∫ t in Ioo 0 S, ∫ x, D.n (t,x) * F (t,x) ∂sliceVolume D t := by
  have hm : AEMeasurable (fun q => ENNReal.ofReal (D.n q)) (flatVolume D) := lapse_aemeasurable D
  have ht : ∀ᵐ q ∂flatVolume D, ENNReal.ofReal (D.n q) < ⊤ :=
    .of_forall fun _ => ENNReal.ofReal_lt_top
  have hs : ∀ᵐ q ∂flatVolume D, q.1 ∈ Icc 0 S := by
    refine mem_of_superset (compl_mem_ae_iff.mpr (flatVolume_compl D)) fun q hq => ?_
    exact (not_not.mp hq).1
  have hn : ∀ᵐ q ∂flatVolume D, (ENNReal.ofReal (D.n q)).toReal • F q = D.n q * F q := by
    filter_upwards [hs] with q hq
    rw [ENNReal.toReal_ofReal (D.positive q.1 hq q.2).le,smul_eq_mul]
  have hi : Integrable (fun q => D.n q * F q) (flatVolume D) := by
    rw [slabVolume,integrable_withDensity_iff_integrable_smul₀' hm ht] at hF
    exact hF.congr hn
  rw [slabVolume,integral_withDensity_eq_integral_toReal_smul₀ hm ht,integral_congr_ae hn,
    ← integral_Icc_eq_integral_Ioo]
  exact Measure.integral_compProd hi

/-- A function that is continuous on the closed slab and vanishes off `[0,S] × K₀` is integrable
for the spacetime volume and on every slice. -/
theorem compact_integrable {W : Type*} [NormedAddCommGroup W] {F : Event → W} {K₀ : Set Space}
    (hF : ContinuousOn F (side (Icc 0 S) Space)) (hK : IsCompact K₀)
    (h₀ : ∀ q ∈ side (Icc 0 S) Space, q.2 ∉ K₀ → F q = 0) :
    Integrable F (slabVolume D) ∧
      ∀ t ∈ Icc 0 S, Integrable (fun x => F (t,x)) (sliceVolume D t) := by
  obtain ⟨h₁,h₂⟩ := compact_volumes hS D hK
  have hC : IsCompact (Icc 0 S ×ˢ K₀) := isCompact_Icc.prod hK
  constructor
  · have hc : ContinuousOn F (Icc 0 S ×ˢ K₀) := hF.mono (prod_mono_right (subset_univ K₀))
    obtain ⟨C,hC'⟩ := hC.exists_bound_of_continuousOn hc
    haveI : IsFiniteMeasure ((slabVolume D).restrict (Icc 0 S ×ˢ K₀)) :=
      ⟨by rwa [Measure.restrict_apply_univ]⟩
    have h₃ : IntegrableOn F (Icc 0 S ×ˢ K₀) (slabVolume D) :=
      ⟨hc.aestronglyMeasurable_of_isCompact hC hC.measurableSet,
        .of_bounded (C := C) ((ae_restrict_mem hC.measurableSet).mono hC')⟩
    refine h₃.integrable_of_ae_notMem_eq_zero ?_
    filter_upwards [slabVolume_mem D] with q hq h
    exact h₀ q ⟨hq,mem_univ _⟩ fun h' => h ⟨hq,h'⟩
  · intro t ht
    have hc : Continuous fun x => F (t,x) := continuousOn_univ.mp
      (hF.comp (Continuous.prodMk_right t).continuousOn fun x _ => ⟨ht,mem_univ x⟩)
    haveI := (PhaseSlab.sliceVolume_properties D t).1
    exact hc.integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK fun x hx => h₀ (t,x) ⟨ht,mem_univ x⟩ hx)

/-! ### The divergence theorem -/

/-- **The flux formula on the whole product.** The divergence and the flux densities are integrable,
and `∫ div Y dμ₄ = ∫ n dt(Y) dμ_S - ∫ n dt(Y) dμ_0`. -/
theorem product_flux {Y : Event → ℝ × Space} {K₀ : Set Space}
    (hY : SmoothVector (Time.Domain.closedInterval hS) Y) (hK : IsCompact K₀)
    (h₀ : ∀ q ∈ side (Icc 0 S) Space, q.2 ∉ K₀ → Y q = 0) :
    Integrable (D.currentDivergence Y) (slabVolume D) ∧
    (∀ t ∈ Icc 0 S, Integrable (fun x => D.n (t,x) * (Y (t,x)).1) (sliceVolume D t)) ∧
    ∫ q, D.currentDivergence Y q ∂slabVolume D =
      (∫ x, D.n (S,x) * (Y (S,x)).1 ∂sliceVolume D S) -
        ∫ x, D.n (0,x) * (Y (0,x)).1 ∂sliceVolume D 0 := by
  let χ := chartAt Space (0:Space)
  have hχ : χ ∈ maximalAtlas 𝓘(ℝ,Space) ∞ Space := chart_mem_maximalAtlas _
  let b : OrthonormalBasis (Fin 3) ℝ Space :=
    (stdOrthonormalBasis ℝ Space).reindex (finCongr D.dimension)
  let ρ : Event → ℝ := D.density b.toBasis χ
  let Z : Event → ℝ × Space := fun z => ρ z • Y z
  have hr : rep χ Y = Y := rep_space 0 Y
  have hR : region (Time.Domain.closedInterval hS) χ = side (Icc 0 S) Space :=
    inter_eq_left.mpr fun z _ => ⟨mem_univ _,mem_univ _⟩
  have hY' : ContDiffOn ℝ ∞ Y (side (Icc 0 S) Space) := Buffer.vector_contDiff hY
  have hZ : ContDiffOn ℝ 1 Z (Icc 0 S ×ˢ univ) :=
    ((hR ▸ D.smooth_density b.toBasis hχ).smul hY').of_le (by simp)
  have hZ₀ (t) (ht : t ∈ Icc 0 S) (y) (hy : y ∉ K₀) : Z (t,y) = 0 := by
    change ρ (t,y) • Y (t,y) = 0
    rw [h₀ (t,y) ⟨ht,mem_univ _⟩ hy,smul_zero]
  have hρ {t : ℝ} (ht : t ∈ Icc 0 S) (y : Space) : ρ (t,y) =
      D.n (t,y) * metricDensity b (D.spatialIn χ (t,y)) :=
    D.spacetime_density b.toBasis ⟨ht,mem_univ y⟩
  have hn : ContinuousOn D.n (side (Icc 0 S) Space) := smooth_continuousOn D.smooth_lapse
  have hi {t : ℝ} (ht : t ∈ Icc 0 S) {F : Space → ℝ}
      (hF : Integrable (fun x => D.n (t,x) * F x) (sliceVolume D t)) :
      ∫ x, D.n (t,x) * F x ∂sliceVolume D t = ∫ y, ρ (t,y) * F y := by
    rw [sliceVolume_eq D b ht] at hF ⊢
    rw [← ((D.riemannian t ht).toSmoothMetric.integral_chart b hχ hF (subset_univ _)).2]
    refine (setIntegral_univ (μ := volume) (f := fun y : Space => _)).trans
      (integral_congr_ae (.of_forall fun y => ?_))
    exact (mul_right_comm _ _ _).trans (congrArg (· * F y) (hρ ht y).symm)
  have h₁ : ContinuousOn (fun q => D.n q * (Y q).1) (side (Icc 0 S) Space) :=
    hn.mul (continuous_fst.comp_continuousOn hY'.continuousOn)
  have h₂ : ContinuousOn (D.currentDivergence Y) (side (Icc 0 S) Space) :=
    smooth_continuousOn (D.smooth_divergence hY)
  have h₃ (q) (hq : q ∈ side (Icc 0 S) Space) (hq' : q.2 ∉ K₀) : D.currentDivergence Y q = 0 :=
    D.divergence_zero (isOpen_univ.prod hK.isClosed.isOpen_compl) ⟨mem_univ _,hq'⟩
      (fun p hp hp' => h₀ p ⟨hp',mem_univ _⟩ hp.2) hq.1
  have j₁ := compact_integrable (D := D) h₁ hK fun q hq hq' => by rw [h₀ q hq hq']; exact mul_zero _
  have j₂ := compact_integrable (D := D) h₂ hK h₃
  have h₄ : ContinuousOn (fun q => D.n q * D.currentDivergence Y q) (side (Icc 0 S) Space) :=
    hn.mul h₂
  have j₃ := compact_integrable (D := D) h₄ hK fun q hq hq' => by rw [h₃ q hq hq',mul_zero]
  refine ⟨j₂.1,j₁.2,?_⟩
  have hcap {t : ℝ} (ht : t ∈ Icc 0 S) : ∫ x, D.n (t,x) * (Y (t,x)).1 ∂sliceVolume D t =
      ∫ y, (Z (t,y)).1 := hi ht (j₁.2 t ht)
  rw [slab_iterated j₂.1,hcap (right_mem_Icc.mpr hS.le),hcap (left_mem_Icc.mpr hS.le),
    ← ProductSlab.Regions.interval_trace hS hZ hK hZ₀]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have ht' := Ioo_subset_Icc_self ht
  refine (hi ht' (j₃.2 t ht')).trans (integral_congr_ae (.of_forall fun y => ?_))
  have h := D.divergence_density b.toBasis hY hχ (z := (t,y))
    (show t ∈ interior (Icc 0 S) by rwa [interior_Icc]) (mem_univ y)
  rw [hr] at h
  exact h

end Curvature.Aggregation.OrientedGram

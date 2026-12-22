import Curvature.Coulomb.Setting.Smooth
import Curvature.Geometry.InverseMetric
import Curvature.Hilbert.ManifoldEnergy

/-!
# Lengths and integrable classes of vector-valued fields

For `st:coulomb-restart:setting`. In coordinates the slot pairing contracts the entries
with the inverse metric matrix. Hence the length of a field with Borel entries is
measurable, and it is continuous for a smooth field.
-/

open Filter MeasureTheory Set Module Manifold IsManifold Function Bundle
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Coulomb

open Harmonic (X volumeMeasure)
open Atlas (coefficients constantField)
open Chart (gram)

local notation "I" => 𝓘(ℝ, X)

variable {M V : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {i : ℕ}
    {g : BilinearField I M} (hg : IsRiemannian I g)

/-- The slot pairing, with the inverse metric on every slot and the product of the values. -/
abbrev pair (U W : Field M V i) : M → ℝ := Sequence.Bundle.pair hg U W

/-- The pointwise tensor length. -/
abbrev length (U : Field M V i) : M → ℝ := Sequence.Bundle.length hg U

theorem length_function (v : M → V) (x : M) : length hg (function v) x = ‖v x‖ :=
  Sequence.Bundle.length_scalar hg _ x

/-- Contraction of the entries with the inverse matrix in any chart. -/
theorem pair_entries {χ : OpenPartialHomeomorph M X} (hχ : χ ∈ maximalAtlas I ∞ M)
    (U W : Field M V i) {y : X} (hy : y ∈ χ.target) :
    pair hg U W (χ.symm y) = ∑ a : Fin i → Fin 3, ∑ d : Fin i → Fin 3,
      (∏ k, (gram (coefficients χ g y) axes)⁻¹ (a k) (d k)) *
        ⟪entry χ U a y,entry χ W d y⟫ := by
  let e := Atlas.differential hχ (χ.map_target hy)
  let b : Basis (Fin 3) ℝ (TangentSpace I (χ.symm y)) := axes.map e.symm.toLinearEquiv
  have hb (k : Fin 3) : b k = constantField χ (axes k) (χ.symm y) := by
    rw [Basis.map_apply]
    exact (DFunLike.congr_fun (ContinuousLinearMap.inverse_equiv e) (axes k)).symm
  have hG : LinearMap.BilinForm.toMatrix b (g (χ.symm y)).toBilinForm =
      gram (coefficients χ g y) axes := by
    ext k l
    rw [LinearMap.BilinForm.toMatrix_apply,Chart.gram_apply,hb,hb,constantField_symm hχ hy,
      constantField_symm hχ hy]
    rfl
  rw [pair,Sequence.Bundle.pair_contract hg b,hG]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
  rw [show b ∘ a = fun j => constantField χ (axes (a j)) (χ.symm y) from funext fun j => hb _,
    show b ∘ d = fun j => constantField χ (axes (d j)) (χ.symm y) from funext fun j => hb _]
  rfl

theorem length_eq_sqrt (U : Field M V i) (x : M) : length hg U x = √(pair hg U U x) := by
  rw [pair,Sequence.Bundle.pair_self,Real.sqrt_sq (Sequence.Bundle.length_nonneg hg U x)]

include hg in
/-- The inverse matrix is smooth on the chart target. -/
theorem inverse_entry {χ : OpenPartialHomeomorph M X} (hχ : χ ∈ maximalAtlas I ∞ M)
    (k l : Fin 3) :
    ContinuousOn (fun y => (gram (coefficients χ g y) axes)⁻¹ k l) χ.target :=
  ((hg.toSmoothMetric.chart_metric hχ).smooth_inverse_entry axes k l).continuousOn

section Measure

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

/-- Measurability may be checked in the charts. -/
theorem measurable_of_charts {B : Type*} [NormedAddCommGroup B] {f : M → B}
    (h : ∀ χ ∈ maximalAtlas I ∞ M, AEStronglyMeasurable (f ∘ χ.symm) (volume.restrict χ.target)) :
    AEStronglyMeasurable f (volumeMeasure hg) := by
  let S := fun p : M => (chartAt X p).source
  obtain ⟨t,ht,he⟩ := TopologicalSpace.isOpen_iUnion_countable S (fun p => (chartAt X p).open_source)
  have hc : ⋃ p, S p = univ := iUnion_eq_univ_iff.mpr fun p => ⟨p,mem_chart_source X p⟩
  have hs (p : M) : AEStronglyMeasurable f ((volumeMeasure hg).restrict (S p)) := by
    let χ := chartAt X p
    have hχ : χ ∈ maximalAtlas I ∞ M := chart_mem_maximalAtlas p
    have hm := h χ hχ
    have hk := (hm.stronglyMeasurable_mk.aestronglyMeasurable (μ :=
      ((volumeMeasure hg).restrict χ.source).map χ)).comp_aemeasurable
        (χ.continuousOn.aemeasurable χ.open_source.measurableSet)
    refine hk.congr ?_
    have ha : ∀ᵐ x ∂(volumeMeasure hg).restrict χ.source, f x = hm.mk _ (χ x) := by
      rw [Hilbert.ManifoldEnergy.ae_chart_iff hg hχ]
      filter_upwards [hm.ae_eq_mk,ae_restrict_mem χ.open_target.measurableSet] with y hy hy'
      rw [χ.right_inv hy',← hy]
      rfl
    filter_upwards [ha] with x hx using hx.symm
  rw [← Measure.restrict_univ (μ := volumeMeasure hg),← hc,← he,biUnion_eq_iUnion]
  haveI := ht.to_subtype
  exact aestronglyMeasurable_iUnion_iff.mpr fun p => hs p

/-- Classes with Borel entries in every chart and finite norm. -/
structure Mem (p : ℝ≥0∞) (U : Field M V i) : Prop where
  borel : ∀ χ ∈ maximalAtlas I ∞ M, ∀ J, AEStronglyMeasurable (entry χ U J) (volume.restrict χ.target)
  finite : eLpNorm (length hg U) p (volumeMeasure hg) < ⊤

/-- The norm of a class in `Lᵖ`. -/
def size (p : ℝ≥0∞) (U : Field M V i) : ℝ := (eLpNorm (length hg U) p (volumeMeasure hg)).toReal

theorem pair_measurable {U W : Field M V i}
    (hU : ∀ χ ∈ maximalAtlas I ∞ M, ∀ J, AEStronglyMeasurable (entry χ U J) (volume.restrict χ.target))
    (hW : ∀ χ ∈ maximalAtlas I ∞ M, ∀ J, AEStronglyMeasurable (entry χ W J) (volume.restrict χ.target)) :
    AEStronglyMeasurable (pair hg U W) (volumeMeasure hg) := by
  refine measurable_of_charts hg fun χ hχ => ?_
  have hm : AEStronglyMeasurable (fun y => ∑ a : Fin i → Fin 3, ∑ d : Fin i → Fin 3,
      (∏ k, (gram (coefficients χ g y) axes)⁻¹ (a k) (d k)) * ⟪entry χ U a y,entry χ W d y⟫)
      (volume.restrict χ.target) := by
    refine Finset.aestronglyMeasurable_fun_sum _ fun a _ =>
      Finset.aestronglyMeasurable_fun_sum _ fun d _ => ?_
    refine ((continuousOn_finsetProd _ fun k _ => inverse_entry hg hχ (a k) (d k)
      ).aestronglyMeasurable χ.open_target.measurableSet).mul ?_
    exact (hU χ hχ a).inner (hW χ hχ d)
  exact hm.congr ((ae_restrict_mem χ.open_target.measurableSet).mono fun y hy =>
    (pair_entries hg hχ U W hy).symm)

variable {hg}

theorem Mem.memLp {p : ℝ≥0∞} {U : Field M V i} (h : Mem hg p U) :
    MemLp (length hg U) p (volumeMeasure hg) := by
  refine ⟨?_,h.finite⟩
  have hm := (pair_measurable hg h.borel h.borel).aemeasurable.sqrt.aestronglyMeasurable
  exact hm.congr (.of_forall fun x => (length_eq_sqrt hg U x).symm)

theorem Mem.congr {p : ℝ≥0∞} {U W : Field M V i} (h : Mem hg p U)
    (he : ∀ᵐ x ∂volumeMeasure hg, U x = W x) : Mem hg p W where
  borel χ hχ J := (h.borel χ hχ J).congr ((Hilbert.ManifoldEnergy.ae_chart hg hχ he).mono
    fun y hy => by rw [entry,entry,hy])
  finite := by
    refine (eLpNorm_congr_ae ?_).trans_lt h.finite
    filter_upwards [he] with x hx
    simp only [length,Sequence.Bundle.length,hx]

end Measure

/-- A smooth field has continuous length. -/
theorem Smooth.length_continuous {U : Field M V i} (hU : Smooth U) : Continuous (length hg U) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  let χ := chartAt X p
  have hχ : χ ∈ maximalAtlas I ∞ M := chart_mem_maximalAtlas p
  have hp : p ∈ χ.source := mem_chart_source X p
  have hc : ContinuousOn (fun y => ∑ a : Fin i → Fin 3, ∑ d : Fin i → Fin 3,
      (∏ k, (gram (coefficients χ g y) axes)⁻¹ (a k) (d k)) * ⟪entry χ U a y,entry χ U d y⟫)
      χ.target :=
    continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun d _ =>
      (continuousOn_finsetProd _ fun k _ => inverse_entry hg hχ (a k) (d k)).mul
        ((hU.entries hχ a).continuousOn.inner (hU.entries hχ d).continuousOn)
  have h := (hc.comp χ.continuousOn fun x hx => χ.map_source hx).sqrt
  refine (h.continuousAt (χ.open_source.mem_nhds hp)).congr ?_
  filter_upwards [χ.open_source.mem_nhds hp] with x hx
  rw [length_eq_sqrt]
  have hh := pair_entries hg hχ U U (χ.map_source hx)
  rw [χ.left_inv hx] at hh
  exact congrArg Real.sqrt hh.symm

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]

/-- Smooth fields with compact support lie in every `Lᵖ`. -/
theorem Smooth.mem {U : Field M V i} (hU : Smooth U) {K : Set M} (hK : IsCompact K)
    (hz : ∀ x ∉ K, U x = 0) (p : ℝ≥0∞) : Mem hg p U where
  borel χ hχ J := (hU.entries hχ J).continuousOn.aestronglyMeasurable χ.open_target.measurableSet
  finite := by
    letI : IsLocallyFiniteMeasure (volumeMeasure hg) :=
      (hg.volumeMeasure_properties (EuclideanSpace.basisFun (Fin 3) ℝ)).1
    exact ((hU.length_continuous hg).memLp_of_hasCompactSupport (HasCompactSupport.intro hK
      fun x hx => (Sequence.Bundle.length_eq_zero hg U x).mpr (hz x hx))).2

end Curvature.Coulomb

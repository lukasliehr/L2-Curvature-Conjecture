import Curvature.Geometry.BorelNorm.Core

/-!
# Continuous components of smooth tensors and metric pairings

For `st:fd008-1:borel-norm` and its use in `st:sequence:scaling`,
the ambient tensors are evaluated on all tangent directions along
a continuous map, without taking a pullback to the smaller tangent space.
-/

open Filter Module Set MeasureTheory
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature

variable {E H M N ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]
    [TopologicalSpace N] {j : N → M} {p : ℕ}

open Observer (chartBasis chartBasis_map)

variable {g : BilinearField I M} {b : Basis ι ℝ E}
    {F : ∀ x : M, Tensor (TangentSpace I x) 0 p}

namespace BorelNorm

omit [FiniteDimensional ℝ E] in
private theorem component_eq {a y : M} (hy : y ∈ (extChartAt I a).source)
    (b : Basis ι ℝ E) (F : ∀ x : M, Tensor (TangentSpace I x) 0 p)
    (P : Tensor.Index ι 0 p) :
    Coarea.tensorEntry I b F a P.1 P.2 (extChartAt I a y) =
      Tensor.components (chartBasis b a y hy) 0 p (F y) P := by
  let c (z : M) := Tensor.evaluate
    (fun t => (b.dualBasis (P.1 t)).comp (chartD I a z).toLinearMap)
    (fun t => (chartD I a z).inverse (b (P.2 t))) (F z)
  change c ((extChartAt I a).symm (extChartAt I a y)) = _
  rw [(extChartAt I a).left_inv hy,Tensor.components_eq_evaluate]
  refine congrArg₂ (fun α v => Tensor.evaluate α v (F y)) (Subsingleton.elim _ _) ?_
  funext k
  exact (Coarea.coordinateBasis_apply hy b (P.2 k)).symm

omit [FiniteDimensional ℝ E] in
theorem continuous_components (hj : Continuous j) (hF : Coarea.RegularTensor I b ∞ F)
    (a : M) (P : Tensor.Index ι 0 p) :
    Continuous (fun x : j ⁻¹' (extChartAt I a).source =>
      Tensor.components (chartBasis b a (j x) x.property) 0 p (F (j x)) P) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let c := fun z : j ⁻¹' (extChartAt I a).source => extChartAt I a (j z)
  have hc : ContinuousAt c x :=
    (continuousAt_extChartAt' x.property).comp (f := j ∘ Subtype.val)
      (hj.comp continuous_subtype_val).continuousAt
  obtain ⟨f,U,ho,hu,hs,he⟩ := hF a (c x) ((extChartAt I a).map_source x.property) P.1 P.2
  have hh : ContinuousAt (f ∘ c) x :=
    (hs.continuousOn.continuousAt (ho.mem_nhds hu)).comp hc
  apply hh.congr_of_eventuallyEq
  filter_upwards [hc.preimage_mem_nhds (ho.mem_nhds hu)] with y hy
  exact ((he ⟨(extChartAt I a).map_source y.property,hy⟩).trans (component_eq y.property b F P)).symm

theorem continuous_pair (hg : SmoothMetric I g) (hj : Continuous j) (a : M)
    (ha : ∀ x, j x ∈ (extChartAt I a).source) (u v : ∀ x, TangentSpace I (j x))
    (hu : Continuous fun x => chartD I a (j x) (u x))
    (hv : Continuous fun x => chartD I a (j x) (v x)) :
    Continuous fun x => g (j x) (u x) (v x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨G,U,A⟩ := hg.local_extension (j x) a (ha x)
  have hc := (continuousAt_extChartAt' (ha x)).comp (hj.continuousAt (x := x))
  have hG := A.metric.smooth.continuousOn.continuousAt (A.metric.isOpen.mem_nhds A.mem)
  have h : ContinuousAt (G ∘ ((extChartAt I a) ∘ j)) x := ContinuousAt.comp hG hc
  apply ((h.clm_apply hu.continuousAt).clm_apply hv.continuousAt).congr_of_eventuallyEq
  filter_upwards [hc.preimage_mem_nhds (A.metric.isOpen.mem_nhds A.mem)] with y hy
  exact (A.eval (ha y) hy (u y) (v y)).symm

omit [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι] in
private theorem continuous_basis (b : Basis ι ℝ E) (a : M)
    (ha : ∀ x, j x ∈ (extChartAt I a).source) (i : ι) :
    Continuous fun x => chartD I a (j x) (chartBasis b a (j x) (ha x) i) := by
  simp only [chartBasis_map]
  exact continuous_const

omit [Fintype ι] [DecidableEq ι] in
theorem continuous_flat (hg : SmoothMetric I g) (hj : Continuous j)
    (b : Basis ι ℝ E) (a : M) (i k : ι) :
    Continuous fun x : j ⁻¹' (extChartAt I a).source =>
      let B := chartBasis b a (j x) x.property
      hg.flat (j x) (B i) (B k) := by
  let y := fun x : j ⁻¹' (extChartAt I a).source => j x
  have ha (x) : y x ∈ (extChartAt I a).source := x.property
  exact continuous_pair hg (hj.comp continuous_subtype_val) a ha
    (fun x => chartBasis b a (y x) (ha x) i) (fun x => chartBasis b a (y x) (ha x) k)
    (continuous_basis b a ha i) (continuous_basis b a ha k)

variable {T : ∀ x, TangentSpace I (j x)}

omit [Fintype ι] [DecidableEq ι] in
theorem continuous_observerFlat (hg : IsLorentzian I g) (hj : Continuous j)
    (ht : ∀ x, g (j x) (T x) (T x) = -1)
    (hn : ∀ a, ContinuousOn (fun x => chartD I a (j x) (T x)) (j ⁻¹' (extChartAt I a).source))
    (b : Basis ι ℝ E) (a : M) (i k : ι) :
    Continuous fun x : j ⁻¹' (extChartAt I a).source =>
      let B := chartBasis b a (j x) x.property
      hg.observerFlat (ht x) (B i) (B k) := by
  let y := fun x : j ⁻¹' (extChartAt I a).source => j x
  have ha (x) : y x ∈ (extChartAt I a).source := x.property
  have h (l : ι) := continuous_pair hg.toSmoothMetric (hj.comp continuous_subtype_val) a ha
    (fun x => chartBasis b a (y x) (ha x) l) (fun x => T x)
    (continuous_basis b a ha l) (hn a).restrict
  simp only [hg.observerFlat_apply]
  exact (continuous_flat hg.toSmoothMetric hj b a i k).add
    ((continuous_const.mul (h i)).mul (h k))

end BorelNorm
end Curvature

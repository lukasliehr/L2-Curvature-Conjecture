import Curvature.Harmonic.Chart
import Curvature.Geometry.InverseMetric
import Curvature.Tensor.MetricField
import Curvature.Geometry.GeometricCurvature

/-!
# Continuity and local finiteness of mixed tensor norms

Part 3, `st:harmonic-a:conventions`, item 1. In a fixed chart the full
pairing is a finite sum of products of metric entries, inverse entries
and tensor coefficients. The continuity proof is relative to the given
subset. Only the closure needs to be compact for the norm bound.
-/

open Filter MeasureTheory Module Set IsManifold
open scoped ENNReal ContDiff Manifold Topology

noncomputable section

namespace Curvature.IsRiemannian

open Atlas

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] {g : BilinearField 𝓘(ℝ,E) M}
    {χ : OpenPartialHomeomorph M E} {r s : ℕ} {F : Tensor.Field E M r s}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Set M}

local notation "I" => 𝓘(ℝ,E)

theorem continuousOn_tensorNorm_chart (hg : IsRiemannian I g) (b : Basis ι ℝ E)
    (hχ : χ ∈ maximalAtlas I ∞ M) {W : Set E} (hW : W ⊆ χ.target)
    (hF : ∀ i j, ContinuousOn (Tensor.inChart b χ F i j) W) :
    ContinuousOn (fun y => hg.tensorNorm (F (χ.symm y))) W := by
  let c (i : Tensor.Index ι r s) := Tensor.inChart b χ F i.1 i.2
  let A (y : E) := Chart.gram (coefficients χ g y) b
  let Q := fun y => ∑ i : Tensor.Index ι r s, ∑ j : Tensor.Index ι r s,
    c i y * c j y *
      ((∏ l, A y (i.1 l) (j.1 l)) * ∏ l, (A y)⁻¹ (i.2 l) (j.2 l))
  have ha (i j) : ContinuousOn (fun y => A y i j) W := by
    simp only [A,Chart.gram_apply]
    exact (((hg.chart_metric hχ).smooth.continuousOn.clm_apply continuousOn_const).clm_apply
      continuousOn_const).mono hW
  have hc : ContinuousOn Q W := by
    refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      ((hF i.1 i.2).mul (hF j.1 j.2)).mul (ContinuousOn.mul ?_ ?_)
    · exact continuousOn_finsetProd _ fun _ _ => ha _ _
    · exact continuousOn_finsetProd _ fun _ _ =>
        ((hg.chart_metric hχ).smooth_inverse_entry b _ _).continuousOn.mono hW
  refine hc.sqrt.congr ?_
  intro y hy
  obtain ⟨p,hp,rfl⟩ := χ.surjOn (hW hy)
  dsimp only
  rw [χ.left_inv hp, tensorNorm, Tensor.metricNorm,
    Tensor.metricPair_components (coordinateBasis hχ hp b) (hg.flat p) (hg.symm p)]
  simp only [Q,c,A,Tensor.inChart_apply b hχ hp,hg.gram_in_chart hχ hp b]

theorem continuousOn_tensorNorm (hg : IsRiemannian I g) (b : Basis ι ℝ E)
    (hF : ∀ χ ∈ maximalAtlas I ∞ M, ∀ i j, ContinuousOn (Tensor.inChart b χ F i j)
      (χ.target ∩ χ.symm ⁻¹' U)) :
    ContinuousOn (fun p => hg.tensorNorm (F p)) U := by
  intro p hp
  let χ := chartAt E p
  have hχ := chart_mem_maximalAtlas («I» := I) (n := ∞) p
  have hm : p ∈ χ.source := mem_chart_source _ _
  have hc := hg.continuousOn_tensorNorm_chart b hχ inter_subset_left (hF χ hχ)
  have he : ContinuousOn (fun x => hg.tensorNorm (F x)) (U ∩ χ.source) := by
    refine (hc.comp (χ.continuousOn.mono inter_subset_right) ?_).congr ?_
    · intro x hx
      exact ⟨χ.map_source hx.2,show χ.symm (χ x) ∈ U by rw [χ.left_inv hx.2]; exact hx.1⟩
    · intro x hx
      exact congrArg (fun q => hg.tensorNorm (F q)) (χ.left_inv hx.2).symm
  exact (he p ⟨hp,hm⟩).mono_of_mem_nhdsWithin
    (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (χ.open_source.mem_nhds hm)))

theorem tensorNorm_regularOn (hg : IsRiemannian I g) {b : Basis ι ℝ E}
    {k : ℕ∞ω} (hF : Tensor.RegularOn b k F U) :
    ContinuousOn (fun p => hg.tensorNorm (F p)) U :=
  hg.continuousOn_tensorNorm b fun χ hχ i j => (hF χ hχ i j).continuousOn

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] (hg : IsRiemannian 𝓘(ℝ,E) g) (b : OrthonormalBasis ι ℝ E)

theorem memLp_tensorNorm {p : ℝ≥0∞} (hU : MeasurableSet U)
    (hF : ∀ χ ∈ maximalAtlas I ∞ M, ∀ i j, ContinuousOn (Tensor.inChart b.toBasis χ F i j)
      (χ.target ∩ χ.symm ⁻¹' U)) (hfin : eLpNorm (fun x => hg.tensorNorm (F x)) p
        ((hg.volumeMeasure b).restrict U) < ⊤) :
    MemLp (fun x => hg.tensorNorm (F x)) p ((hg.volumeMeasure b).restrict U) :=
  ⟨(hg.continuousOn_tensorNorm b.toBasis hF).aestronglyMeasurable hU,hfin⟩

theorem memLp_tensorNorm_of_compact (p : ℝ≥0∞) (hk : IsCompact (closure U))
    (hF : ContinuousOn (fun x => hg.tensorNorm (F x)) (closure U)) :
    MemLp (fun x => hg.tensorNorm (F x)) p ((hg.volumeMeasure b).restrict U) := by
  have hμ := (hg.volumeMeasure_properties b).2.1 (closure U) hk
  letI : IsFiniteMeasure ((hg.volumeMeasure b).restrict (closure U)) :=
    isFiniteMeasure_restrict.mpr hμ.ne
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hF
  have h := MemLp.of_bound (hF.aestronglyMeasurable (μ := hg.volumeMeasure b)
    isClosed_closure.measurableSet) (p := p) C
    ((ae_restrict_mem isClosed_closure.measurableSet).mono fun _ hx => hC _ hx)
  exact h.mono_measure (Measure.restrict_mono_set _ subset_closure)

theorem tensorNorm_finite (p : ℝ≥0∞) (hk : IsCompact (closure U))
    (hF : ∀ χ ∈ maximalAtlas I ∞ M, ∀ i j, ContinuousOn (Tensor.inChart b.toBasis χ F i j)
      (χ.target ∩ χ.symm ⁻¹' closure U)) :
    eLpNorm (fun x => hg.tensorNorm (F x)) p ((hg.volumeMeasure b).restrict U) < ⊤ :=
  (hg.memLp_tensorNorm_of_compact b p hk (hg.continuousOn_tensorNorm b.toBasis hF)).2

end Curvature.IsRiemannian

namespace Curvature.Harmonic

open Atlas

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold 𝓘(ℝ,X) ∞ M]
    {g : BilinearField 𝓘(ℝ,X) M} (hg : IsRiemannian 𝓘(ℝ,X) g)
    {p : M} {χ : OpenPartialHomeomorph M X}

local notation "I" => 𝓘(ℝ,X)

theorem ricci_apply (α : Fin 0 → Dual ℝ (TangentSpace I p)) (v : Fin 2 → TangentSpace I p) :
    Tensor.evaluate α v (ricci hg p) = hg.ricciValue p (v 0) (v 1) := by
  letI := tangent_finite I p
  rw [← Tensor.covariant_apply,ricci,LinearEquiv.apply_symm_apply]
  have h : ![v 0,v 1] = v := by funext i; fin_cases i <;> rfl
  rw [SmoothMetric.ricciValue,h]
  rfl

theorem ricci_inChart (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source)
    (u v : TangentSpace I p) :
    hg.ricciValue p u v = Chart.ricci (coefficients χ g) (χ p)
      (differential hχ hp u) (differential hχ hp v) := by
  let L : X →L[ℝ] X := (differential hχ hp).toContinuousLinearMap.comp (chartD I p p).inverse
  have hc := chartD_invertible I (mem_extChartAt_source p)
  have he : (differential hχ hp).toContinuousLinearMap.IsInvertible :=
    ⟨differential hχ hp,rfl⟩
  have hi : L.IsInvertible := he.comp hc.inverse
  rw [hg.ricciValue_eq]
  refine Chart.traceL_eq_of_intertwines (A := Chart.ricciEnd (hg.representative p)
    (extChartAt I p p) (chartD I p p u) (chartD I p p v))
    (B := Chart.ricciEnd (coefficients χ g) (χ p) (differential hχ hp u)
      (differential hχ hp v)) hi ?_
  intro w
  obtain ⟨w,rfl⟩ := hc.surjective w
  have hL : L (chartD I p p w) = differential hχ hp w := by
    rw [show L (chartD I p p w) = differential hχ hp
      ((chartD I p p).inverse (chartD I p p w)) from rfl, hc.inverse_apply_self]
  rw [hL]
  exact hg.mixed_inChart hχ hp w u v

theorem ricci_regular (b : Basis (Fin 3) ℝ X) :
    Tensor.RegularOn b ∞ (E := X) (ricci hg) univ := by
  intro χ hχ i j
  rw [preimage_univ,inter_univ]
  have h := (hg.chart_metric hχ).smooth_ricci
  refine ((h.clm_apply (contDiffOn_const (c := b (j 0)))).clm_apply
    (contDiffOn_const (c := b (j 1)))).congr ?_
  intro y hy
  obtain ⟨p,hp,rfl⟩ := χ.surjOn hy
  rw [Tensor.inChart_apply b hχ hp,Tensor.components_eq_evaluate,ricci_apply,
    ricci_inChart hg hχ hp]
  simp only [Function.comp_apply,coordinateBasis_apply,ContinuousLinearEquiv.apply_symm_apply]

theorem ricciSize_finite [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {U : Set M} (hk : IsCompact (closure U)) : ricciSize hg U < ⊤ := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have h := hg.tensorNorm_regularOn (ricci_regular hg b.toBasis)
  exact (hg.memLp_tensorNorm_of_compact b 2 hk (h.mono (subset_univ _))).2

end Curvature.Harmonic

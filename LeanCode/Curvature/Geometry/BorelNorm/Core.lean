import Curvature.Geometry.NormScaling
import Curvature.Geometry.ObserverMeasure
import Curvature.Measure.Coarea

/-!
# Continuity of a full contraction along a map

Lemma `st:fd008-1:borel-norm`. Work on each inverse image of an
extended chart source. The chosen basis includes the transverse
direction at a boundary point. Empty products in rank zero are retained.
-/

open Filter Module Set MeasureTheory
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature

namespace Tensor

/-- A patch may have varying fibres and arbitrary chosen frames. -/
theorem continuous_metricNorm_frame {N ι : Type*} [TopologicalSpace N]
    [Fintype ι] [DecidableEq ι] {V : N → Type*} [∀ x, AddCommGroup (V x)]
    [∀ x, Module ℝ (V x)] {p : ℕ}
    (b : ∀ x, Basis ι ℝ (V x)) (L : ∀ x, V x ≃ₗ[ℝ] Dual ℝ (V x))
    (F : ∀ x, Tensor (V x) 0 p) (hs : ∀ x u v, L x u v = L x v u)
    (hL : ∀ i j, Continuous fun x => L x (b x i) (b x j))
    (hF : ∀ P, Continuous fun x => components (b x) 0 p (F x) P) :
    Continuous (fun x => metricNorm (L x) (F x)) := by
  let Q := fun x => Matrix.of fun i j => L x (b x i) (b x j)
  have hc : Continuous Q := continuous_matrix hL
  have hd (x) : (Q x).det ≠ 0 := by
    letI := Module.Finite.of_basis (b x)
    have hn : (L x).toLinearMap.Nondegenerate := by
      apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
      intro u hu
      apply (L x).injective
      ext v
      rw [map_zero]
      exact hu v
    have he : Q x = LinearMap.BilinForm.toMatrix (b x) (L x).toLinearMap := by
      ext i j
      rw [LinearMap.BilinForm.toMatrix_apply]
      rfl
    rw [he]
    exact (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (b x)).mp hn
  have hi : Continuous (fun x => (Q x)⁻¹) := by
    refine continuous_iff_continuousAt.mpr fun x =>
      (continuousAt_matrix_inv (Q x) ?_).comp hc.continuousAt
    simpa only [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv] using
      continuousAt_inv₀ (hd x)
  have he (x) := metricPair_components (b x) (L x) (hs x) (F x) (F x)
  simp_rw [metricNorm, he]
  exact Continuous.sqrt (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ =>
    ((hF i).mul (hF k)).mul
      ((continuous_finsetProd _ fun l _ => hL (i.1 l) (k.1 l)).mul
        (continuous_finsetProd _ fun l _ => hi.matrix_elem (i.2 l) (k.2 l))))

end Tensor

variable {E H M N ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]
    [TopologicalSpace N] {j : N → M} {p : ℕ}

namespace BorelNorm

open Observer (chartBasis)

omit [FiniteDimensional ℝ E] in
/-- No smoothness of the parameter space is required for the local gluing. -/
theorem continuous_along (hj : Continuous j) (b : Basis ι ℝ E)
    (L : ∀ x, TangentSpace I (j x) ≃ₗ[ℝ] Dual ℝ (TangentSpace I (j x)))
    (F : ∀ x, Tensor (TangentSpace I (j x)) 0 p)
    (hs : ∀ x u v, L x u v = L x v u)
    (hL : ∀ a i k, Continuous fun x : j ⁻¹' (extChartAt I a).source =>
      let B := chartBasis b a (j x) x.property
      L x (B i) (B k))
    (hF : ∀ a P, Continuous fun x : j ⁻¹' (extChartAt I a).source =>
      Tensor.components (chartBasis b a (j x) x.property) 0 p (F x) P) :
    Continuous fun x => Tensor.metricNorm (L x) (F x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let U := j ⁻¹' (extChartAt I (j x)).source
  have hu : U ∈ 𝓝 x :=
    ((isOpen_extChartAt_source _).preimage hj).mem_nhds (mem_extChartAt_source _)
  have hc : ContinuousOn (fun x => Tensor.metricNorm (L x) (F x)) U := by
    rw [continuousOn_iff_continuous_restrict]
    exact Tensor.continuous_metricNorm_frame
      (V := fun z : U => TangentSpace I (j z))
      (fun z => chartBasis b (j x) (j z) z.property) (fun z => L z) (fun z => F z)
      (fun z => hs z) (hL (j x)) (hF (j x))
  exact hc.continuousAt hu

variable [MeasurableSpace N] [OpensMeasurableSpace N]

/-- `st:fd008-1:borel-norm` for positive definite forms supplied directly
on the tangent spaces over the map j. -/
theorem measurable (hj : Continuous j) (b : Basis ι ℝ E)
    (h : ∀ x, LinearMap.BilinForm ℝ (TangentSpace I (j x)))
    (F : ∀ x, Tensor (TangentSpace I (j x)) 0 p)
    (hs : ∀ x u v, h x u v = h x v u)
    (hp : ∀ x v, v ≠ 0 → 0 < h x v v)
    (hh : ∀ a i k, Continuous fun x : j ⁻¹' (extChartAt I a).source =>
      let B := chartBasis b a (j x) x.property
      h x (B i) (B k))
    (hF : ∀ a P, Continuous fun x : j ⁻¹' (extChartAt I a).source =>
      Tensor.components (chartBasis b a (j x) x.property) 0 p (F x) P) :
    letI := fun q : M => tangent_finite I q
    Measurable fun x => ENNReal.ofReal
      (Tensor.metricNorm ((h x).toDual (Tensor.positive_nondegenerate (hp x))) (F x) ^ 2) := by
  letI := fun q : M => tangent_finite I q
  exact (ENNReal.continuous_ofReal.comp ((continuous_along hj b
    (fun x => (h x).toDual (Tensor.positive_nondegenerate (hp x))) F hs hh hF).pow 2)).measurable

end BorelNorm
end Curvature

import Curvature.Geometry.ComponentExtension
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Metric components on an arbitrary manifold

The manifold carrier has its own universe. All coordinate directions belong to
the model space `E`, even at boundary points. The ambient tangent space has its
ordinary topological vector space structure and needs no chosen norm.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature

open Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A real bilinear field on ambient tangent spaces. -/
abbrev BilinearField (M : Type*) [TopologicalSpace M] [ChartedSpace H M] :=
  ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ

/-- The ambient differential of an extended chart. -/
def chartD (a p : M) : TangentSpace I p →L[ℝ] E :=
  mfderiv I 𝓘(ℝ, E) (extChartAt I a) p

theorem chartD_invertible [IsManifold I 1 M] {a p : M} (hp : p ∈ (extChartAt I a).source) :
    (chartD I a p).IsInvertible := isInvertible_mfderiv_extChartAt hp

variable [FiniteDimensional ℝ E]

/-- Pull a continuous bilinear form back into a finite-dimensional model. -/
def pullForm {T : Type*} [TopologicalSpace T] [AddCommGroup T] [Module ℝ T]
    (P : E →L[ℝ] T) (B : T →L[ℝ] T →L[ℝ] ℝ) : Form E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => (B (P u)).comp P
      map_add' := by
        intro u v
        ext w
        simp
      map_smul' := by
        intro r u
        ext w
        simp }

/-- The chart component field. Only its restriction to the chart target is used. -/
def chartMetric (g : BilinearField I M) (a : M) (y : E) : Form E :=
  let p := (extChartAt I a).symm y
  pullForm (chartD I a p).inverse (g p)

theorem chartMetric_apply (g : BilinearField I M) (a : M) (y u v : E) :
    chartMetric I g a y u v =
      let p := (extChartAt I a).symm y
      g p ((chartD I a p).inverse u) ((chartD I a p).inverse v) := rfl

theorem chartMetric_map [IsManifold I 1 M] (g : BilinearField I M) {a p : M}
    (hp : p ∈ (extChartAt I a).source) (u v : TangentSpace I p) :
    chartMetric I g a (extChartAt I a p) (chartD I a p u) (chartD I a p v) = g p u v := by
  rw [chartMetric_apply, (extChartAt I a).left_inv hp]
  exact congrArg₂ (fun z w => g p z w)
    ((chartD_invertible I hp).inverse_apply_self u)
    ((chartD_invertible I hp).inverse_apply_self v)

/-- Symmetry of the ambient tensor in any chart. -/
theorem chartMetric_symm {g : BilinearField I M} (hs : ∀ p u v, g p u v = g p v u)
    (a : M) (y u v : E) : chartMetric I g a y u v = chartMetric I g a y v u :=
  hs _ _ _

/-- In a finite-dimensional model, injectivity of index lowering suffices. -/
theorem Chart.Form.invertible_of_injective {B : Form E} (hB : Function.Injective B) :
    B.IsInvertible := by
  have he : finrank ℝ E = finrank ℝ (Lin E ℝ) :=
    (Subspace.dual_finrank_eq (K := ℝ) (V := E)).symm.trans
      (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := B.toLinearMap) he).mp hB
  exact ⟨(LinearEquiv.ofBijective B.toLinearMap ⟨hB, hs⟩).toContinuousLinearEquiv, rfl⟩

theorem chartMetric_invertible [IsManifold I 1 M] {g : BilinearField I M}
    {a p : M} (hp : p ∈ (extChartAt I a).source) (hnd : Function.Injective (g p)) :
    (chartMetric I g a (extChartAt I a p)).IsInvertible := by
  apply Form.invertible_of_injective
  intro u v huv
  have hD := chartD_invertible I hp
  obtain ⟨z, rfl⟩ := hD.surjective u
  obtain ⟨w, rfl⟩ := hD.surjective v
  apply congrArg (chartD I a p)
  apply hnd
  ext r
  rw [← chartMetric_map I g hp z r, ← chartMetric_map I g hp w r, huv]

/-- The local component convention of `st:coarea:conventions` (C1). The open sets
and the extensions may differ from one component to another. -/
def HasSmoothEntriesAt {ι : Type*} (b : Basis ι ℝ E) (g : BilinearField I M) (a p : M) : Prop :=
  ∀ i j, ∃ (U : Set E) (u : E → ℝ), IsOpen U ∧ extChartAt I a p ∈ U ∧ ContDiffOn ℝ ∞ u U ∧
    EqOn u (fun y => chartMetric I g a y (b i) (b j)) ((extChartAt I a).target ∩ U)

/-- An open metric representative agrees with a given geometric metric on the
portion of the chart which belongs to the manifold. -/
structure MetricRepresentative (g : BilinearField I M) (a p : M) (G : E → Form E)
    (U : Set E) : Prop where
  source : p ∈ (extChartAt I a).source
  mem : extChartAt I a p ∈ U
  metric : IsMetricOn G U
  agrees : EqOn G (chartMetric I g a) ((extChartAt I a).target ∩ U)

/-- Open metric extension in an actual manifold chart, including a half-space chart.
Each extended form is congruent to the original form at the base point. -/
theorem exists_metricRepresentative [IsManifold I 1 M] {ι : Type*} [Fintype ι]
    {b : Basis ι ℝ E} {g : BilinearField I M} {a p : M}
    (hp : p ∈ (extChartAt I a).source) (hs : ∀ z u v, g z u v = g z v u)
    (hnd : Function.Injective (g p)) (he : HasSmoothEntriesAt I b g a p) :
    ∃ (U : Set E) (G : E → Form E), MetricRepresentative I g a p G U ∧
      ∀ y ∈ U, ∃ P : E ≃ₗ[ℝ] E, ∀ u v, G y u v =
        chartMetric I g a (extChartAt I a p) (P u) (P v) := by
  obtain ⟨U, G, hu, hg, ha, hP⟩ := exists_metric_extension_of_entries b
    ((extChartAt I a).map_source hp) he (fun z _ => chartMetric_symm I hs a z)
    (chartMetric_invertible I hp hnd)
  exact ⟨U, G, ⟨hp, hu, hg, ha⟩, hP⟩

end Curvature

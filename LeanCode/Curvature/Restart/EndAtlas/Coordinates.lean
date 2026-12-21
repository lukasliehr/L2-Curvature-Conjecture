import Curvature.Restart.EndAtlas.Product
import Curvature.Harmonic.GluedMetric.Charts

/-!
# Normal arrays after a spatial change of radius

The metric and second form undergo the same change of their two
covariant slots. The larger chart extends through the unit sphere
and its matrix entries agree with those in the original chart far
enough out on the same end.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.EndAtlas
open Harmonic (X metricMatrix)
open Weighted (exterior vol)
open Temporal (Leaf)
local notation "S" => 𝓘(ℝ,X)

open Harmonic.MetricChange (changed jac)
open RicciCoordinates (Mat)

private theorem same_matrix {N : Type*} [TopologicalSpace N] [ChartedSpace X N]
    {a b : OpenPartialHomeomorph N X} (ha : a ∈ maximalAtlas S ∞ N)
    (hb : b ∈ maximalAtlas S ∞ N) (k : BilinearField S N) {x : X}
    (hx : x ∈ a.target) (hy : x ∈ b.target) (he : a.symm =ᶠ[𝓝 x] b.symm) :
    metricMatrix a k x = metricMatrix b k x := by
  have hm : a.symm x ∈ b.source := he.eq_of_nhds.symm ▸ b.map_target hy
  have ht : b ∘ a.symm =ᶠ[𝓝 x] b ∘ b.symm := he.fun_comp b
  refine (Harmonic.metricMatrix_changed hb ha k hx hm).trans ?_
  refine Eq.trans ?_ (Harmonic.metricMatrix_changed hb hb k hy (b.map_target hy)).symm
  unfold changed jac
  rw [ht.fderiv_eq (𝕜 := ℝ),ht.eq_of_nhds]

namespace End

variable {D : MaximalData} (A : End D) {r : ℝ} (hr : A.R < r) (Ψ : Change (r+1))

theorem matrix_changed (k : BilinearField S D.M) {x : X} (hx : x ∈ exterior 1) :
    metricMatrix (A.chart hr Ψ).chart k x = changed (metricMatrix A.Φ k) Ψ.chart.symm x := by
  have hy : x ∈ (A.Φ.trans Ψ.chart).target := (A.chart hr Ψ).target.symm.le hx
  have ht : A.Φ ∘ (A.Φ.trans Ψ.chart).symm =ᶠ[𝓝 x] Ψ.chart.symm := by
    filter_upwards [(A.Φ.trans Ψ.chart).open_target.mem_nhds hy] with y h
    exact A.Φ.right_inv h.2
  refine (Harmonic.metricMatrix_changed A.atlas (A.chart hr Ψ).atlas k hy
    ((A.Φ.trans Ψ.chart).map_target hy).1).trans ?_
  change changed _ (A.Φ ∘ (A.Φ.trans Ψ.chart).symm) x = _
  unfold changed jac
  rw [ht.fderiv_eq (𝕜 := ℝ),ht.eq_of_nhds]

theorem matrix_wide (k : BilinearField S D.M) {x : X} (hx : x ∈ exterior 1) :
    metricMatrix (A.chart hr Ψ).chart k x = metricMatrix (A.wideChart Ψ) k x :=
  same_matrix (A.chart hr Ψ).atlas (A.wide_atlas Ψ) k ((A.chart hr Ψ).target.symm.le hx)
    ((A.wide_target hr Ψ).symm.le ((by norm_num : (1/2:ℝ) ≤ 1).trans_lt hx))
    (((exterior 1).isOpen.eventually_mem hx).mono fun _ hy => A.chart_inverse hr Ψ hy)

include hr in
theorem matrix_fixed (k : BilinearField S D.M) :
    EqOn (metricMatrix (A.wideChart Ψ) k) (metricMatrix A.Φ k) (exterior (r+1+1)) := by
  intro x hx
  have hm : 1 < ‖x‖ := (by linarith [A.radius] : (1:ℝ) ≤ r+1+1).trans_lt hx
  refine (A.matrix_wide hr Ψ k hm).symm.trans ?_
  exact same_matrix (A.chart hr Ψ).atlas A.atlas k ((A.chart hr Ψ).target.symm.le hm)
    (A.target.symm.le ((by linarith : A.R ≤ r+1+1).trans_lt hx))
    (((exterior (r+1+1)).isOpen.eventually_mem hx).mono fun _ hy => A.fixed hr Ψ hy)

end End

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {D : MaximalData} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F)

def metric (χ : OpenPartialHomeomorph D.M X) (s : ℝ) : X → Mat 3 :=
  metricMatrix χ (d.product.metric s) - 1

def second (χ : OpenPartialHomeomorph D.M X) (s : ℝ) : X → Mat 3 :=
  metricMatrix χ (d.product.second d.space s)

variable (A : End D) {r : ℝ} (hr : A.R < r) (Ψ : Change (r+1))

theorem metric_apply (s : ↥(univ : Set J)) {x : X} (hx : x ∈ exterior 1) (i j : Fin 3) :
    (endAtlas d A hr Ψ).metricArray s x (i,j) =
      metric d (A.wideChart Ψ) s.val.val x i j := by
  change (Product.atlas d (A.chart hr Ψ)).metricArray s x (i,j) = _
  rw [Product.metric d _ _ hx,EndChart.metricArray_apply,metric,Pi.sub_apply,Pi.one_apply,
    Matrix.sub_apply,Matrix.one_apply,← A.matrix_wide hr Ψ _ hx]
  rfl

theorem second_apply (s : ↥(univ : Set J)) {x : X} (hx : x ∈ exterior 1) (i j : Fin 3) :
    (endAtlas d A hr Ψ).secondArray s x (i,j) =
      second d (A.wideChart Ψ) s.val.val x i j := by
  change (Product.atlas d (A.chart hr Ψ)).secondArray s x (i,j) = _
  rw [Product.second d _ _ hx,EndChart.array_apply,second,← A.matrix_wide hr Ψ _ hx]
  rfl

theorem transformed (s : ↥(univ : Set J)) {x : X} (hx : x ∈ exterior 1) (i j : Fin 3) :
    (endAtlas d A hr Ψ).metricArray s x (i,j) =
      (changed (metricMatrix A.Φ (d.product.metric s.val.val)) Ψ.chart.symm x - 1) i j ∧
    (endAtlas d A hr Ψ).secondArray s x (i,j) =
      changed (second d A.Φ s.val.val) Ψ.chart.symm x i j := by
  rw [metric_apply d A hr Ψ s hx,second_apply d A hr Ψ s hx,metric,second,second,
    Pi.sub_apply,Pi.one_apply,← A.matrix_wide hr Ψ _ hx,← A.matrix_wide hr Ψ _ hx,
    A.matrix_changed hr Ψ _ hx,A.matrix_changed hr Ψ _ hx]
  exact ⟨rfl,rfl⟩

end Curvature.Restart.EndAtlas

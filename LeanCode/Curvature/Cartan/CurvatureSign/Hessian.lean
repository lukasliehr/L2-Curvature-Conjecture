import Curvature.Cartan.CurvatureSign.Insert
import Curvature.Cartan.CurvatureSign.Vectors
import Curvature.Tensor.Commutation.Action

/-!
# The extra covariant slot in the Hessian

The differential is computed on an extension only at the given point.
No ambient extension of the manifold or global extension of its fields
is required. The bracket is the manifold Lie bracket also on a face.
-/

open Filter Module Set IsManifold VectorField
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Cartan
open Chart Tensor Cap

variable {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [Fintype ι] [DecidableEq ι] {r s : ℕ} {p : M}
    {g : BilinearField I M} {b : Basis ι ℝ E} {F : Ambient I M r s}
    {O : Set M} {Y : ∀ q : M, TangentSpace I q}
    (ha : HasChartExtensions I I (id : M → M)) (hg : SmoothMetric I g)

theorem plug_insert {A : SmoothChart I M} (h : p ∈ A.chart.source)
    (b : Basis ι ℝ E) (Y : TangentSpace I p) (W : Tensor (TangentSpace I p) r (s+1)) :
    componentArray (A.basis ha h b) (insert 0 Y W) =
      plug (coord b (A.D p Y)) (componentArray (A.basis ha h b) W) := by
  ext i j
  simp only [componentArray,plug,Matrix.of_apply,insert_first,SmoothChart.dual_apply,coord]
  rfl

theorem along_components {A : SmoothChart I M} (R : Rep A g b F p)
    (X : ∀ q : M, TangentSpace I q) :
    componentArray (A.basis ha R.source b) (along ha g b X F p) =
      corrected b R.metric R.tensor (A.chart.extend I p) (A.D p (X p)) := by
  ext i j
  rw [componentArray,Matrix.of_apply,along,R.localDerivative_eq ha,R.insert_value]

theorem along_insert {W : Ambient I M r (s+1)} (R : Rep (preferred ha p) g b W p)
    (hp : p ∈ O) (X : ∀ q : M, TangentSpace I q) (hY : VectorSmoothOn I Y O) :
    along ha g b X (fun q => insert 0 (Y q) (W q)) p =
      insert 0 (cov hg X Y p) (W p) + insert 0 (Y p) (along ha g b X W p) := by
  let A := preferred ha p
  let e := A.basis ha R.source b
  have P : MetricRepresentative I g p p R.metric R.domain :=
    ⟨mem_extChartAt_source _,R.mem,R.regular,R.metric_agrees⟩
  obtain ⟨Z,D,C⟩ := hY p hp p P.source
  let S := R.localInsert ha C
  have hZ : A.D p (Y p) = Z (A.chart.extend I p) := (C.eval P.source C.mem).symm
  have hD : A.D p (cov hg X Y p) =
      fderiv ℝ Z (A.chart.extend I p) (A.D p (X p)) +
        christoffel R.metric (A.chart.extend I p) (A.D p (X p)) (Z (A.chart.extend I p)) :=
    vector_eval ha hg hY hp P C _
  have he : componentArray e (W p) = R.tensor (A.chart.extend I p) := by
    ext i j
    rw [R.at_center,entries_apply b _ _ ha R.source]
    rfl
  have hm := corrected_inserted b R.metric (C.smooth.mono (show R.domain ∩ D ⊆ D from
    inter_subset_right)) (A := R.tensor) (fun i j => (R.smooth i j).mono inter_subset_left)
    ((R.regular.isOpen.inter C.isOpen).mem_nhds ⟨R.mem,C.mem⟩) (A.D p (X p))
  have eq : componentArray e (along ha g b X (fun q => insert 0 (Y q) (W q)) p) =
      componentArray e (insert 0 (cov hg X Y p) (W p)) +
        componentArray e (insert 0 (Y p) (along ha g b X W p)) := by
    rw [show e = A.basis ha R.source b from rfl,plug_insert,plug_insert,hD,hZ]
    rw [show componentArray (A.basis ha R.source b) (W p) = _ from he,
        show componentArray (A.basis ha R.source b) (along ha g b X W p) = _
          from along_components ha R X]
    exact (along_components ha S X).trans hm
  apply (components e r s).injective
  funext ⟨i,j⟩
  rw [map_add,Pi.add_apply]
  exact congrArg (fun m => m i j) eq

theorem hessian (R : Rep (preferred ha p) g b F p)
    (hp : p ∈ O) (X : ∀ q : M, TangentSpace I q) (hY : VectorSmoothOn I Y O) :
    insert 0 (Y p) (insert 0 (X p) (localDerivative ha g b (localDerivative ha g b F) p)) =
      along ha g b X (along ha g b Y F) p - along ha g b (cov hg X Y) F p :=
  eq_sub_of_add_eq' (along_insert ha hg (R.localAdvance ha) hp X hY).symm

include hg in
theorem hessian_commutator (R : Rep (preferred ha p) g b F p)
    (hp : p ∈ O) {X : ∀ q : M, TangentSpace I q} (hX : VectorSmoothOn I X O)
    (hY : VectorSmoothOn I Y O) :
    let T := localDerivative ha g b (localDerivative ha g b F) p
    insert 0 (Y p) (insert 0 (X p) T) - insert 0 (X p) (insert 0 (Y p) T) =
      along ha g b X (along ha g b Y F) p - along ha g b Y (along ha g b X F) p -
        along ha g b (mlieBracket I X Y) F p := by
  have he : along ha g b (mlieBracket I X Y) F p =
      along ha g b (cov hg X Y) F p - along ha g b (cov hg Y X) F p := by
    apply (components ((preferred ha p).basis ha R.source b) r s).injective
    funext ⟨i,j⟩
    simp only [along,← torsion hg,insert_first,map_sub,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
  dsimp only
  rw [hessian ha hg R hp X hY,hessian ha hg R hp Y hX,he]
  abel

end Curvature.Cartan

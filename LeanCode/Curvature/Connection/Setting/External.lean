import Curvature.Connection.Setting.Operators
import Curvature.Cartan.CurvatureSign.Hessian
import Curvature.Tensor.OneForm
import Curvature.Tensor.Bilinear

/-!
# External covariant differentiation

Definition 37.1 (`st:connection:setting`), items (3) and (4). An array
of tensors has one real covariant tensor per value coordinate. In
particular a matrix entry is indexed by a pair, and neither of these
indices participates in a connection correction. The formulas below
identify insertion in the tensor derivative with differentiation of
the evaluation minus one term per input vector.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Connection

open Tensor
namespace External

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem insert_bilinear [FiniteDimensional ℝ V] (L : V →ₗ[ℝ] Dual ℝ V) (x y : V) :
    oneFormEquiv V (Tensor.insert 0 x (ofBilinear L)) y = L x y := by
  let b := finBasis ℝ V
  have he (F : Tensor V 0 2) :
      oneFormEquiv V (Tensor.insert 0 x F) y = evaluate Fin.elim0 ![x,y] F := by
    induction F using Tensor.induction b with
    | zero => simp
    | add a c ha hc => simp only [map_add, LinearMap.add_apply, ha, hc]
    | smul t a ha => simp only [map_smul, LinearMap.smul_apply, ha]
    | elem u w => simp [insert_elementary, Fin.prod_univ_two]
  rw [he, ofBilinear_apply]
  rfl

variable {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    {g : BilinearField I M} [Fintype ι] [DecidableEq ι] {b : Basis ι ℝ E}
    {p : M} {X Y Z : ∀ q : M, TangentSpace I q}

def one (I : ModelWithCorners ℝ E H) (η : ∀ q : M, Dual ℝ (TangentSpace I q)) :
    Cap.Ambient I M 0 1 := fun q => (oneFormEquiv _).symm (η q)

def two (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] (W : ∀ q : M, LinearMap.BilinForm ℝ (TangentSpace I q)) :
    Cap.Ambient I M 0 2 :=
  fun q => letI := tangent_finite I q; ofBilinear (W q)

/-- Regularity uses smooth open extensions of each ambient component.
The additional alternating condition on a two-form is explicit. -/
def SmoothArray {α : Type*} {k : ℕ} (I : ModelWithCorners ℝ E H)
    (b : Basis ι ℝ E) (U : α → Cap.Ambient I M 0 k) :=
  ∀ i, Coarea.RegularTensor I b ∞ (U i)

def Alternating (I : ModelWithCorners ℝ E H)
    (W : ∀ q : M, LinearMap.BilinForm ℝ (TangentSpace I q)) :=
  ∀ q v, W q v v = 0

def derivative (ha : HasChartExtensions I I (id : M → M)) (g : BilinearField I M)
    (b : Basis ι ℝ E) {α : Type*} {k : ℕ} (U : α → Cap.Ambient I M 0 k) :
    α → Cap.Ambient I M 0 (k+1) := fun i => Cap.localDerivative ha g b (U i)

variable (ha : HasChartExtensions I I (id : M → M)) (hg : SmoothMetric I g)

include hg in
theorem smooth_derivative {α : Type*} {k : ℕ} {U : α → Cap.Ambient I M 0 k}
    (hu : SmoothArray I b U) : SmoothArray I b (derivative ha g b U) := by
  intro i
  rw [derivative, Cap.localDerivative_global ha hg (hu i)]
  exact Cap.regular_derivative ha hg (hu i)

theorem second {k : ℕ} {F : Cap.Ambient I M 0 k} (hF : Coarea.RegularTensor I b ∞ F)
    (X : ∀ q : M, TangentSpace I q) (hY : SmoothField I Y) (p : M) :
    Tensor.insert 0 (Y p) (Tensor.insert 0 (X p)
      (Cap.localDerivative ha g b (Cap.localDerivative ha g b F) p)) =
        Cap.along ha g b X (Cap.along ha g b Y F) p -
          Cap.along ha g b (fun q => hg.vectorDerivative Y q (X q)) F p :=
  Cartan.hessian ha hg (Cap.chosen ha hg hF p) (mem_univ p) X (fun q _ => hY q)

theorem scalar {F : Cap.Ambient I M 0 0}
    (R : Cap.Rep (Cap.preferred ha p) g b F p) (X : ∀ q : M, TangentSpace I q) :
    scalarEquiv _ (Cap.along ha g b X F p) =
      D I X (fun q => scalarEquiv _ (F q)) p := by
  let a := Cap.preferred ha p
  let i : Fin 0 → ι := Fin.elim0
  have h : ScalarRepresentative I (fun q => scalarEquiv _ (F q)) p p
      (fun y => R.tensor y i i) R.domain := by
    refine ⟨R.regular.isOpen, R.mem, R.smooth i i, ?_⟩
    intro q hq hu
    have hc : q ∈ a.chart.source := by rwa [extChartAt_source] at hq
    have he := R.agrees ⟨(extChartAt I p).map_source hq,hu⟩
    exact (congrArg (fun A => A i i) he).trans
      ((Cap.entries_apply b F a ha hc i i).trans (scalar_component _ _ _ _))
  have hs := congrArg (fun A => A i i) (Cartan.along_components ha R X)
  rw [D, h.deriv (mem_extChartAt_source _) R.mem, ContinuousLinearMap.comp_apply]
  simpa only [componentArray, Matrix.of_apply, scalar_component, Cap.corrected_apply,
    Finset.univ_eq_empty, Finset.sum_empty, add_zero, sub_zero] using! hs

theorem one_deriv {F : Cap.Ambient I M 0 1}
    (R : Cap.Rep (Cap.preferred ha p) g b F p) (X : ∀ q : M, TangentSpace I q)
    (hY : SmoothField I Y) :
    oneFormEquiv _ (Cap.along ha g b X F p) (Y p) =
      D I X (fun q => oneFormEquiv _ (F q) (Y q)) p -
      oneFormEquiv _ (F p) (hg.vectorDerivative Y p (X p)) := by
  have he (q : M) (v : TangentSpace I q) (F : Tensor (TangentSpace I q) 0 1) :
      scalarEquiv _ (Tensor.insert 0 v F) = oneFormEquiv _ F v :=
    letI := tangent_finite I q
    insert_oneForm v F
  obtain ⟨_,_,B⟩ := hY p p (mem_extChartAt_source _)
  have h := scalar ha (R.localInsert ha B) X
  rw [Cartan.along_insert ha hg R (mem_univ p) X (Y := Y) (fun q _ => hY q), map_add] at h
  simp only [he,Cartan.cov] at h
  exact eq_sub_of_add_eq' h

theorem two_deriv {F : Cap.Ambient I M 0 2}
    (R : Cap.Rep (Cap.preferred ha p) g b F p) (X : ∀ q : M, TangentSpace I q)
    (hY : SmoothField I Y) (hZ : SmoothField I Z) :
    oneFormEquiv _ (Tensor.insert 0 (Y p) (Cap.along ha g b X F p)) (Z p) =
      D I X (fun q => oneFormEquiv _ (Tensor.insert 0 (Y q) (F q)) (Z q)) p -
      oneFormEquiv _ (Tensor.insert 0 (hg.vectorDerivative Y p (X p)) (F p)) (Z p) -
      oneFormEquiv _ (Tensor.insert 0 (Y p) (F p)) (hg.vectorDerivative Z p (X p)) := by
  obtain ⟨_,_,B⟩ := hY p p (mem_extChartAt_source _)
  have h := one_deriv ha hg (R.localInsert ha B) X hZ
  rw [Cartan.along_insert ha hg R (mem_univ p) X (Y := Y) (fun q _ => hY q),
    map_add, LinearMap.add_apply, Cartan.cov] at h
  rw [sub_right_comm]
  exact eq_sub_of_add_eq' h

end External
end Curvature.Connection

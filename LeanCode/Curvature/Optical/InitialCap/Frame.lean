import Curvature.Geometry.RicciCoordinates.Metric
import Curvature.Optical.Bootstrap.Frame.Scalar
import Curvature.Optical.InitialCap.Tame

/-!
# The root frame of a static plane

For `st:fd096-3:frame`. The inverse square root is smooth on the cone, so
its derivative and the lower Christoffel symbols are products of bounded
smooth functions of the metric with the metric gradient. The statements
are for families, which places the constant before the metric.
-/

open Filter MeasureTheory Set Module Matrix
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.InitialCap

open Sharp (X)
open Heat.Plane (Comparable Mat)
open Sobolev (axis)
open Bootstrap
open CutTrace (listSize)
open Alignment.MatrixRoots (cone interval invRoot subset_cone compact isOpen_cone invRoot_smooth)
open Parabolic.Graph.Coefficient (project project_eq)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 500000

/-- The entries of the first derivative of a planar matrix field. -/
def slopes (G : X → Mat) (k : Fin 2 × Fin 2 × Fin 2) (y : X) : ℝ :=
  fderiv ℝ G y (axis k.1) k.2.1 k.2.2

/-- The bilinear form of a matrix. -/
def formL : Mat →L[ℝ] Chart.Form X := LinearMap.toContinuousLinearMap {
  toFun := RicciCoordinates.form
  map_add' A B := by
    ext v w
    simp only [_root_.add_apply,RicciCoordinates.form_apply,Matrix.add_apply,add_mul,
      Finset.sum_add_distrib]
  map_smul' c A := by
    ext v w
    simp only [_root_.smul_apply,RicciCoordinates.form_apply,Matrix.smul_apply,smul_eq_mul,
      mul_assoc,Finset.mul_sum,RingHom.id_apply] }

/-- One column of a matrix as a coordinate vector. -/
def column (j : Fin 2) : Mat →L[ℝ] X := LinearMap.toContinuousLinearMap {
  toFun A := WithLp.toLp 2 fun i => A i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl }

section Pointwise
variable {M : ℝ} (P : Comparable M)

theorem form_matrix (x : X) : formL (P.matrix x) = P.g x := by
  ext v w
  change RicciCoordinates.form (P.matrix x) v w = _
  rw [RicciCoordinates.form_apply]
  conv_rhs => rw [← Sobolev.sum_coord_axis v,← Sobolev.sum_coord_axis w]
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Finset.mul_sum,
    Comparable.matrix,Matrix.of_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem frame_column (x : X) (j : Fin 2) : Root.frame P x j = column j (Root.matrix P x) := by
  ext i
  exact Root.entries P x j i

theorem gram_mem (x : X) : Root.gram P x ∈ interval 2 M⁻¹ M := by
  intro v
  change _ ≤ v.ofLp ⬝ᵥ P.matrix x *ᵥ v.ofLp ∧ v.ofLp ⬝ᵥ P.matrix x *ᵥ v.ofLp ≤ _
  rw [P.quadratic]
  exact P.bounds _ _

include P in
theorem order : M⁻¹ ≤ M := (inv_le_one_of_one_le₀ P.one_le).trans P.one_le

theorem gram_project (x : X) : project 2 (P.matrix x) = Root.gram P x :=
  Subtype.ext (project_eq (P.matrix_symm x))

theorem matrix_norm (x : X) : ‖P.matrix x‖ ≤ √((2:ℕ):ℝ) * M :=
  (MatrixBounds.elliptic (P.matrix_symm x) (inv_pos.mpr P.pos) (order P) (gram_mem P x)).1

/-- The coefficient of the rotation in terms of the first derivatives alone. -/
theorem rotation_formula (x v : X) : (Root.plane P).rotation x v =
    P.g x (Root.frame P x 1) (fderiv ℝ (fun y => Root.frame P y 0) x v) + (1/2:ℝ) *
      (fderiv ℝ P.g x v (Root.frame P x 0) (Root.frame P x 1) +
        fderiv ℝ P.g x (Root.frame P x 0) v (Root.frame P x 1) -
          fderiv ℝ P.g x (Root.frame P x 1) v (Root.frame P x 0)) := by
  change P.g x (_ + _) _ = _
  rw [map_add,_root_.add_apply]
  refine congrArg₂ (· + ·) (P.symm _ _ _) ?_
  exact P.chart.christoffel_lower (mem_univ x) v (Root.frame P x 0) (Root.frame P x 1)

/-- The entries of an operator determine the operator. -/
theorem expand_slopes (T : X →L[ℝ] Mat) : T = ∑ k : Fin 2 × Fin 2 × Fin 2,
    ContinuousLinearMap.toSpanSingleton ℝ ((EuclideanSpace.proj k.1 : X →L[ℝ] ℝ).smulRight
      (Matrix.single k.2.1 k.2.2 (1:ℝ))) (T (axis k.1) k.2.1 k.2.2) := by
  ext v i j
  conv_lhs => rw [← Sobolev.sum_coord_axis v]
  simp only [Fintype.sum_prod_type,Fin.sum_univ_two,
    ContinuousLinearMap.toSpanSingleton_apply,_root_.add_apply,_root_.smul_apply,
    ContinuousLinearMap.smulRight_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [Matrix.single,mul_comm]

end Pointwise

section Family
variable {ι : Type*} {η : ι → ℝ} {M : ℝ} {P : ι → Comparable M}

theorem matrix_smooth (P : Comparable M) : ContDiff ℝ ∞ P.matrix := ParallelFrame.matrix_regular P

/-- The square sum of the entries controls the gradient array. -/
theorem slopes_half {G : ι → X → Mat} (hG : ∀ i, ContDiff ℝ ∞ (G i)) (hη : ∀ i, 0 ≤ η i)
    (h : ∀ i, listSize (1/2) (slopes (G i)) ≤ ENNReal.ofReal (η i)) :
    Half η (fun i y => fderiv ℝ (G i) y) := by
  have he (k : Fin 2 × Fin 2 × Fin 2) (i : ι) : ContDiff ℝ ∞ (slopes (G i) k) := by
    have hh := ((hG i).fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c := axis k.1))
    let L : Mat →L[ℝ] ℝ := LinearMap.toContinuousLinearMap {
      toFun A := A k.2.1 k.2.2
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    exact L.contDiff.comp hh
  have hk (k) := Half.of_listed (η := η) (C := 1) (t := fun k i => slopes (G i) k) he
    zero_le_one hη (fun i => by rw [one_mul]; exact h i) k
  refine cast (congrArg (Half η) (funext fun i => funext fun y => ?_))
    (Half.sum (s := Finset.univ) fun k _ => (hk k).clm (ContinuousLinearMap.toSpanSingleton ℝ
      ((EuclideanSpace.proj k.1 : X →L[ℝ] ℝ).smulRight (Matrix.single k.2.1 k.2.2 (1:ℝ)))))
  exact (expand_slopes _).symm

theorem half_slopes {G : ι → X → Mat} (h : Half η (fun i y => fderiv ℝ (G i) y)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, listSize (1/2) (slopes (G i)) ≤ ENNReal.ofReal (C * η i) := by
  refine Half.listed (t := fun k i => slopes (G i) k) fun k => ?_
  let L : Mat →L[ℝ] ℝ := LinearMap.toContinuousLinearMap {
    toFun A := A k.2.1 k.2.2
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  exact (h.const_apply (axis k.1)).clm L

variable (h : Half η (fun i y => fderiv ℝ (P i).matrix y)) (hη : ∀ i, 0 ≤ η i)
    (hT : ∃ T : ℝ, ∀ i, η i ≤ T)
include h hη hT

theorem matrix_tame : Tame η (fun i => (P i).matrix) :=
  .of_half (fun i => matrix_smooth (P i)) ⟨_,fun i y => matrix_norm (P i) y⟩ hη hT h

theorem metric_tame : Tame η (fun i => (P i).g) := by
  refine cast (congrArg (Tame η) (funext fun i => funext fun y => ?_))
    ((matrix_tame h hη hT).clm formL)
  exact form_matrix (P i) y

theorem root_tame : Tame η (fun i => Root.matrix (P i)) := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact .of_half (fun i => (hι.false i).elim) ⟨0,fun i => (hι.false i).elim⟩ hη hT
      ⟨fun i => (hι.false i).elim,fun ℓ => ⟨0,le_rfl,fun i => (hι.false i).elim⟩⟩
  have hp := inv_pos.mpr (P i₀).pos
  refine cast (congrArg (Tame η) (funext fun i => funext fun y => ?_))
    (((matrix_tame h hη hT).clm (project 2)).comp (Φ := invRoot) (compact 2 hp (order (P i₀)))
      (isOpen_cone 2) (subset_cone 2 hp) (invRoot_smooth 2) fun i y => ?_)
  · exact congrArg invRoot (gram_project (P i) y)
  · rw [gram_project]
    exact gram_mem (P i) y

theorem frame_tame (j : Fin 2) : Tame η (fun i y => Root.frame (P i) y j) := by
  refine cast (congrArg (Tame η) (funext fun i => funext fun y => ?_))
    ((root_tame h hη hT).clm (column j))
  exact (frame_column (P i) y j).symm

theorem rotation_half (v : X) : Half η (fun i y => (Root.plane (P i)).rotation y v) := by
  have hg := metric_tame h hη hT
  have he := frame_tame h hη hT
  have h₁ := Half.apply (hg.coef.apply (he 1).coef) ((he 0).slope.const_apply v)
  have h₂ := ((hg.slope.const_apply v).apply' (he 0).coef).apply' (he 1).coef
  have h₃ := ((hg.slope.apply' (he 0).coef).const_apply v).apply' (he 1).coef
  have h₄ := ((hg.slope.apply' (he 1).coef).const_apply v).apply' (he 0).coef
  refine cast (congrArg (Half η) (funext fun i => funext fun y => ?_))
    (h₁.add (((h₂.add h₃).sub h₄).clm ((1/2:ℝ) • ContinuousLinearMap.id ℝ ℝ)))
  exact (rotation_formula (P i) y v).symm

theorem initial_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
    Root.initial (P i) ≤ ENNReal.ofReal (C * η i) :=
  Half.listed (t := fun k i y => (Root.plane (P i)).Γ y k) fun k => rotation_half h hη hT (axis k)

end Family
end Curvature.Optical.InitialCap

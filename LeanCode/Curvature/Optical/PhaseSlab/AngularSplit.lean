import Curvature.Optical.PhaseSlab.AngularObjects

/-!
# Normal and tangential parts of the angular Hessian

Lemma `st:geometry-scope:angular-split`. The first and second angular derivatives of the constant
function `g(N,N) = 1` give `g(A_a,N) = 0` and `g(B_ab,N) = -G_ab`. The decompositions of B and R
and the equality of norms follow by orthogonality.
-/

open Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.PhaseSlab

open Angular (Sphere Space planeAt)
open AngularGeometry AngularGeometry.NormalSlab
open Chart (Form Lin)
open Dispersive (angularD)

theorem length₂_sq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Form V}
    (h : ∀ x, 0 ≤ g x x) {θ : Sphere} (B : planeAt θ →L[ℝ] planeAt θ →L[ℝ] V) :
    length₂ g B ^ 2 = ∑ a, ∑ c,
      g (B (planeBasis θ a) (planeBasis θ c)) (B (planeBasis θ a) (planeBasis θ c)) :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => h _)

private theorem const_deriv {θ : Sphere} (v w : planeAt θ) :
    angularD (fun _ : Sphere => (1:ℝ)) θ v = 0 ∧ roundH (fun _ : Sphere => (1:ℝ)) θ v w = 0 := by
  have h : ((fun _ : Sphere => (1:ℝ)) ∘ Initial.Coercivity.radial) = fun _ => (1:ℝ) := rfl
  constructor
  · rw [angularD_radial contMDiffAt_const]
    change fderiv ℝ ((fun _ : Sphere => (1:ℝ)) ∘ Initial.Coercivity.radial) θ.val v.val = 0
    rw [h,fderiv_fun_const]
    rfl
  · rw [roundH_apply]
    change fderiv ℝ (fderiv ℝ ((fun _ : Sphere => (1:ℝ)) ∘ Initial.Coercivity.radial)) θ.val v.val
      w.val - fderiv ℝ ((fun _ : Sphere => (1:ℝ)) ∘ Initial.Coercivity.radial) θ.val _ = 0
    rw [h,fderiv_fun_const]
    simp

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {D : NormalSlab J E M}
    (P : PositivePhase D (EuclideanSpace ℝ (Fin 2)) (univ : Set Sphere)) {p : ℝ × M} {θ : Sphere}
    (hp : p.1 ∈ J.carrier) (v w : planeAt θ)
include hp

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem unit_const : (fun ν => D.slice p (normal P p ν) (normal P p ν)) = fun _ => 1 :=
  funext fun ν => normal_unit P hp (mem_univ ν)

/-- `g(A_a,N) = 0`. -/
theorem normalD_normal : D.slice p (normalD P p θ v) (normal P p θ) = 0 := by
  have hs := (D.riemannian p.1 hp).symm p.2
  have h := (angular_quad (g := D.slice p) hs (normal_smooth P hp (mem_univ θ)) v v).1
  rw [unit_const P hp,(const_deriv v v).1] at h
  rw [show D.slice p (normalD P p θ v) (normal P p θ) = D.slice p (normal P p θ) _ from hs _ _]
  change 0 = 2 * D.slice p (normal P p θ) (normalD P p θ v) at h
  linarith

/-- `A_a` lies in the screen. -/
theorem normalD_screen : ((0:ℝ),normalD P p θ v) ∈ screen P p θ :=
  (mem_screen P hp (mem_univ θ)).mpr
    ⟨rfl,(dx_ker P hp (mem_univ θ) _).mpr (normalD_normal P hp v)⟩

/-- `B_ab = B_ba`. -/
theorem normalH_symm : normalH P p θ v w = normalH P p θ w v :=
  roundH_symm (normal_smooth P hp (mem_univ θ)) v w

/-- `g(B_ab,N) = -G_ab`. -/
theorem normalH_normal :
    D.slice p (normalH P p θ v w) (normal P p θ) = -normalG P p θ v w := by
  have hs := (D.riemannian p.1 hp).symm p.2
  have h := (angular_quad (g := D.slice p) hs (normal_smooth P hp (mem_univ θ)) v w).2
  rw [unit_const P hp,(const_deriv v w).2] at h
  rw [show D.slice p (normalH P p θ v w) (normal P p θ) = D.slice p (normal P p θ) _ from hs _ _,
    normalG_apply]
  change 0 = 2 * D.slice p (normalD P p θ v) (normalD P p θ w) +
    2 * D.slice p (normal P p θ) (normalH P p θ v w) at h
  linarith

/-- `B_ab = C_ab - G_ab N`. -/
theorem normalH_split :
    normalH P p θ v w = normalC P p θ v w - normalG P p θ v w • normal P p θ := by
  rw [normalC_apply,projN_apply,normalH_normal P hp,neg_smul]
  abel

/-- `R_ab = C_ab - H_ab N`. -/
theorem normalR_split :
    normalR P p θ v w = normalC P p θ v w - normalE P p θ v w • normal P p θ := by
  rw [normalR_apply,normalH_split P hp,normalE_apply,sub_smul]
  abel

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- `C_ab` is orthogonal to N. -/
theorem normalC_normal : D.slice p (normalC P p θ v w) (normal P p θ) = 0 :=
  projN_normal P hp (mem_univ θ) _

omit v w in
/-- `|R|² = |C|² + |H|²` for the full tensors. -/
theorem normalR_length : length₂ (D.slice p) (normalR P p θ) ^ 2 =
    length₂ (D.slice p) (normalC P p θ) ^ 2 +
      length₂ (ContinuousLinearMap.mul ℝ ℝ) (normalE P p θ) ^ 2 := by
  have hs := (D.riemannian p.1 hp).symm p.2
  have hpos (x : E) : 0 ≤ D.slice p x x := by
    by_cases hx : x = 0
    · rw [hx,map_zero]
    · exact ((D.riemannian p.1 hp).positive p.2 _ hx).le
  rw [length₂_sq hpos,length₂_sq hpos,length₂_sq (g := ContinuousLinearMap.mul ℝ ℝ)
    (fun x => mul_self_nonneg x),← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h1 := normalC_normal P hp (planeBasis θ a) (planeBasis θ c)
  have h2 : D.slice p (normal P p θ) (normalC P p θ (planeBasis θ a) (planeBasis θ c)) = 0 :=
    (hs _ _).trans h1
  rw [normalR_split P hp]
  simp only [map_sub,map_smul,sub_apply,smul_apply,h1,h2,normal_unit P hp (mem_univ θ),
    smul_eq_mul,ContinuousLinearMap.mul_apply']
  ring

end Curvature.Optical.PhaseSlab

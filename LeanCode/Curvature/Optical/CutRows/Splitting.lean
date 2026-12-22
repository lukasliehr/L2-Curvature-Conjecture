import Curvature.Optical.CutRows.Entries

/-!
# Tangential and normal pairings in the affine chart

The complementary term in the connection is obtained by differentiating
a zero pairing on the cut. In particular both null second forms are
symmetric there. All tangent tests use the fixed affine insertion.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.CutRows

open Chart CutAmbient CutLevel NormalFoliation
open Tensor (oneFormEquiv)

variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [AddCommGroup V] [Module ℝ V]

local notation "Z" => ℝ × E
attribute [local instance] CutLevel.finite

variable {C : CutLevel E M} {t v : ℝ} {Q : Box E} {A : C.ChartAt}
    {p : C.level v} {s : Screen V} {L : C.Lift p s}

theorem perpendicular (h : C.Patch t A Q) {x : E} (hx : x ∈ Q.Y) (u : Plane) :
    Q.g (t,x) (Q.L (t,x)) (C.vertical u) = 0 ∧ Q.g (t,x) (Q.B (t,x)) (C.vertical u) = 0 := by
  let w := C.split.symm (0,u)
  have hz : (t,x) ∈ Q.W := ⟨h.time,hx⟩
  have he := h.spatial_derivative hx w
  unfold w at he
  rw [C.labels_deriv hz,C.split.apply_symm_apply] at he
  have hd : fderiv ℝ Q.U (t,x) (space w) = 0 :=
    neg_eq_zero.mp (congrArg (fun z : Labels => z.2.1) he)
  have hv : Q.h (t,x) (Q.V (t,x)) w = 0 := by
    rw [Box.V,map_smul,smul_apply,grad,(Q.block.spatial_invertible hz).self_apply_inverse,
      spatialD,ContinuousLinearMap.comp_apply,spaceL_apply,hd,smul_zero]
  rw [show C.vertical u = space w from rfl,Q.L_eq,Q.B_eq,map_add,map_sub,add_apply,
    sub_apply,Q.time_space hz,Q.block.space_space hz,hv,add_zero,sub_zero]
  exact ⟨rfl,rfl⟩

variable (R : C.Realization t A Q L)

theorem normal_pair {N : (ℝ × E) → (ℝ × E)}
    (hN : ContDiffOn ℝ ∞ N Q.W)
    (hn : ∀ x ∈ Q.Y, ∀ u, Q.g (t,x) (N (t,x)) (C.vertical u) = 0)
    (x y : C.tangent p) :
    Q.g (atCut t A p) (christoffel Q.g (atCut t A p) (R.push x) (R.push y)) (N (atCut t A p)) =
      -Q.second N (atCut t A p) (R.push x) (R.push y) := by
  have hd := (((Q.block.ambient.smooth.clm_apply hN).clm_apply
    (contDiffOn_const (c := R.push y))).contDiffAt
    (Q.isOpen.mem_nhds (mem_box R))).differentiableAt (by simp)
  have he := derivative_eq R hd (differentiableAt_const (0:ℝ))
    (fun z hz => by
      rw [← show C.vertical (R.frame y) = R.push y from R.vertical_eq y]
      exact hn _ hz.2 _) x
  rw [pair_deriv Q.block.ambient (mem_box R) hN contDiffOn_const,D_const,
    fderiv_const_apply,zero_apply,Q.block.ambient.symm _ (mem_box R) (N _)] at he
  exact eq_neg_of_add_eq_zero_right he

theorem normal_symm {N : (ℝ × E) → (ℝ × E)}
    (hN : ContDiffOn ℝ ∞ N Q.W)
    (hn : ∀ x ∈ Q.Y, ∀ u, Q.g (t,x) (N (t,x)) (C.vertical u) = 0)
    (x y : C.tangent p) :
    Q.second N (atCut t A p) (R.push x) (R.push y) =
      Q.second N (atCut t A p) (R.push y) (R.push x) := by
  apply neg_injective
  rw [← normal_pair R hN hn,← normal_pair R hN hn,Q.block.ambient.christoffel_symm (mem_box R)]

namespace Model

variable [FiniteDimensional ℝ V] {R} {F : Tensor V 0 4} {f : Fields C v}
    (m : Model R F f)
include m

theorem outgoing_eq : R.linear (s.T + s.N) = Q.L (atCut t A p) := by
  rw [map_add,m.time,m.space,Q.L_eq]

theorem incoming_eq : R.linear (s.T - s.N) = Q.B (atCut t A p) := by
  rw [map_sub,m.time,m.space,Q.B_eq]

theorem χ_symm (x y : C.tangent p) : bilinear (f.χ p) x y = bilinear (f.χ p) y x := by
  rw [two_value R m.outgoing,two_value R m.outgoing]
  exact normal_symm R Q.L_smooth (fun _ hx u => (perpendicular R.patch hx u).1) x y

theorem χBar_symm (x y : C.tangent p) : bilinear (f.χBar p) x y = bilinear (f.χBar p) y x := by
  rw [two_value R m.incoming,two_value R m.incoming]
  exact normal_symm R Q.B_smooth (fun _ hx u => (perpendicular R.patch hx u).2) x y

theorem normal_L (x y : C.tangent p) :
    Q.g (atCut t A p) (christoffel Q.g (atCut t A p) (R.push x) (R.push y))
      (Q.L (atCut t A p)) = -bilinear (f.χ p) x y := by
  rw [two_value R m.outgoing]
  exact normal_pair R Q.L_smooth (fun _ hx u => (perpendicular R.patch hx u).1) x y

theorem normal_B (x y : C.tangent p) :
    Q.g (atCut t A p) (christoffel Q.g (atCut t A p) (R.push x) (R.push y))
      (Q.B (atCut t A p)) = -bilinear (f.χBar p) x y := by
  rw [two_value R m.incoming]
  exact normal_pair R Q.B_smooth (fun _ hx u => (perpendicular R.patch hx u).2) x y

theorem normal_deriv (x : C.tangent p) :
    let z := atCut t A p
    Q.g z (D Q.g Q.L z (R.push x)) (Q.L z) = 0 ∧
    Q.g z (D Q.g Q.B z (R.push x)) (Q.B z) = 0 ∧
    Q.g z (D Q.g Q.L z (R.push x)) (Q.B z) = 2 * oneFormEquiv _ (f.κ p) x ∧
    Q.g z (D Q.g Q.B z (R.push x)) (Q.L z) = -2 * oneFormEquiv _ (f.κ p) x := by
  rw [one_value R m.torsion,vector_horizontal R x]
  exact Q.normal_rows m.unit (mem_box R) _

theorem decompose (u : Z) :
    let z := atCut t A p
    u = R.π u - (Q.g z u (Q.B z) / 2) • Q.L z - (Q.g z u (Q.L z) / 2) • Q.B z := by
  have h := congrArg R.linear (L.decomposition (R.linear.symm u))
  rw [map_sub,map_sub,map_smul,map_smul,R.metric,R.metric,
    R.linear.apply_symm_apply,m.incoming_eq,m.outgoing_eq] at h
  exact h

theorem pair_split (u w : Z) :
    let z := atCut t A p
    Q.g z u w = Q.g z (R.π u) w - Q.g z u (Q.B z) / 2 * Q.g z w (Q.L z) -
      Q.g z u (Q.L z) / 2 * Q.g z w (Q.B z) := by
  have h := congrArg (fun y => Q.g (atCut t A p) y w) (m.decompose u)
  dsimp only at h ⊢
  rw [map_sub,map_sub,sub_apply,sub_apply,map_smul,smul_apply,smul_eq_mul,map_smul,
    smul_apply,smul_eq_mul,Q.block.ambient.symm _ (mem_box R) (Q.L _),
    Q.block.ambient.symm _ (mem_box R) (Q.B _)] at h
  exact h

end Model
end Curvature.Optical.CutRows

import Curvature.Heat.Plane.Metric
import Curvature.Optical.MassiveShear.Coefficients.Operator

/-!
# The cuts as oriented planes in the optical chart

For `st:fd116-1:coefficients`. At a fixed time, level and angle the metric `γ` and the columns of
`G = γ^{-1/2}` make the plane of the labels `y` an oriented plane with an orthonormal frame. The
block operator of this plane is exactly `A_i∂_{y^i}+B`.
-/

open Filter Set Module
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.MassiveShear

open Alignment.MatrixRoots (invRoot_pos)
open Angular (Space)
open Sharp (X)
open Sharp.Frame (Basis₂ basis)
open Sobolev (axis)

namespace Geometry

variable {S : ℝ} {G : Geometry S} (P : Patch) (h : G.Exterior) (hc : G.Coordinates)
  {t : ℝ} (ht : t ∈ Icc 0 S) (v : ℝ) {ϑ : X} (hϑ : ϑ ∈ P.W)

include h hc in
/-- The frame vectors are linearly independent. -/
theorem Exterior.frame_independent {z : ℝ × Space × X} (hz : z ∈ (G.box P.toWindow).dom) :
    LinearIndependent ℝ fun a => G.frameA P a z := by
  refine Fintype.linearIndependent_iff.mpr fun g hg j => ?_
  have h₁ := congrArg (fun w => G.gammaA P z w (G.frameA P j z)) hg
  simp only [map_sum,_root_.sum_apply,map_smul,smul_apply,h.frame_ortho P hc hz,smul_eq_mul,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,map_zero,zero_apply] at h₁
  exact h₁

/-- The frame `(G_{ia})_i` as a basis of the plane. -/
def Exterior.frameBasis {z : ℝ × Space × X} (hz : z ∈ (G.box P.toWindow).dom) : Basis₂ :=
  basisOfLinearIndependentOfCardEqFinrank (h.frame_independent P hc hz) (by simp)

theorem Exterior.frameBasis_apply {z : ℝ × Space × X} (hz : z ∈ (G.box P.toWindow).dom)
    (a : Fin 2) : h.frameBasis P hc hz a = G.frameA P a z :=
  congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) a

/-- The frame has the matrix `γ^{-1/2}` in the coordinate axes. -/
theorem Exterior.frameBasis_transition {z : ℝ × Space × X} (hz : z ∈ (G.box P.toWindow).dom) :
    Tensor.transition (h.frameBasis P hc hz) basis = G.rootA P z := by
  refine Matrix.ext fun i a => ?_
  rw [Tensor.transition_apply,h.frameBasis_apply]
  have h₁ : basis.dualBasis i (G.frameA P a z) = G.frameA P a z i := by
    rw [Basis.dualBasis_apply]
    rfl
  rw [h₁,frameA,colL_apply]
  exact sum_axis_apply (fun i => G.rootA P z i a) i

/-- The cut in the optical chart, with the metric `γ` and the frame `E`. -/
def Exterior.plane : Massive.Plane where
  g y := G.gammaA P (G.pointA P t v ϑ y)
  smooth := h.label_smooth P hc (h.gammaA_zero P hc).smooth ht v hϑ
  metric := by
    have h₁ := h.gamma_range P hc
    exact (Heat.Plane.Comparable.mk (c := h₁.choose) h₁.choose_spec.1
      (fun y => G.gammaA P (G.pointA P t v ϑ y))
      (h.label_smooth P hc (h.gammaA_zero P hc).smooth ht v hϑ)
      (fun y => gammaA_symm P (point_mem P ht v hϑ y))
      fun y => h₁.choose_spec.2 _ (point_mem P ht v hϑ y)).riemannian
  e y := h.frameBasis P hc (point_mem P ht v hϑ y)
  regular i := by
    have h₁ := h.label_smooth P hc (h.frameA_zero P hc i).smooth ht v hϑ
    rwa [show (fun y => G.frameA P i (G.pointA P t v ϑ y)) = _ from
      funext fun y => (h.frameBasis_apply P hc (point_mem P ht v hϑ y) i).symm] at h₁
  ortho y i j := by
    rw [h.frameBasis_apply,h.frameBasis_apply]
    exact h.frame_ortho P hc (point_mem P ht v hϑ y) i j
  oriented y := by
    rw [h.frameBasis_transition]
    exact (invRoot_pos (h.gram_cone P hc (point_mem P ht v hϑ y))).det_pos

theorem Exterior.plane_e (y : X) (a : Fin 2) :
    (h.plane P hc ht v hϑ).e y a = G.frameA P a (G.pointA P t v ϑ y) :=
  h.frameBasis_apply P hc (point_mem P ht v hϑ y) a

/-- The connection form of the plane is the array `ω`. -/
theorem Exterior.plane_omega (y w : X) (a b : Fin 2) :
    (h.plane P hc ht v hϑ).omega y w a b = G.omegaA P a b (G.pointA P t v ϑ y) w := by
  set L := h.plane P hc ht v hϑ with hL
  have hm := (point_mem P ht v hϑ y : G.pointA P t v ϑ y ∈ (G.box P.toWindow).dom)
  have h₁ : (fun y => L.e y b) = fun y => G.frameA P b (G.pointA P t v ϑ y) :=
    funext fun y => h.plane_e P hc ht v hϑ y b
  have h₂ := (h.label_deriv P hc (h.frameA_zero P hc b).smooth ht v hϑ y).fderiv
  have h₃ := (h.label_deriv P hc (h.gammaA_zero P hc).smooth ht v hϑ y).fderiv
  have h₄ : _root_.Curvature.Chart.IsMetricOn L.g univ := by
    have h₅ := h.gamma_range P hc
    exact (Heat.Plane.Comparable.mk (c := h₅.choose) h₅.choose_spec.1 L.g L.smooth
      (fun y => gammaA_symm P (point_mem P ht v hϑ y))
      fun y => h₅.choose_spec.2 _ (point_mem P ht v hϑ y)).chart
  have h₆ := h₄.christoffel_lower (mem_univ y) w (L.e y b) (L.e y a)
  have h₇ : fderiv ℝ L.g y = G.sy P (G.gammaA P) (G.pointA P t v ϑ y) := h₃
  change L.g y (fderiv ℝ (fun y => L.e y b) y w + _root_.Curvature.Chart.christoffel L.g y w
    (L.e y b)) (L.e y a) = _
  rw [map_add,add_apply,h₆,h₁,h₂,h₇,omegaA_apply,_root_.Curvature.Chart.koszul_apply,
    h.plane_e P hc ht v hϑ y a,h.plane_e P hc ht v hϑ y b]
  rfl

section Blocks

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [NormedSpace ℝ W]
  [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W] (D : Massive.Block W)

/-- The operator `D+i` has the expression `A_i∂_{y^i}+B` in the optical chart. -/
theorem Exterior.expr_eq (u : X → W) (y : X) :
    D.expr (h.plane P hc ht v hϑ) u y + Complex.I • u y =
      ∑ j, G.coeffA D P j (G.pointA P t v ϑ y) (fderiv ℝ u y (axis j)) +
        G.coeffB D P (G.pointA P t v ϑ y) (u y) := by
  set z := G.pointA P t v ϑ y with hz
  have h₁ (i : Fin 2) : Massive.spin (h.plane P hc ht v hϑ) y i = G.spinA P i z := by
    change (h.plane P hc ht v hϑ).omega y ((h.plane P hc ht v hϑ).e y i) 1 0 = _
    rw [h.plane_omega,h.plane_e]
    rfl
  have h₂ (i : Fin 2) : fderiv ℝ u y ((h.plane P hc ht v hϑ).e y i) =
      ∑ j, G.rootA P z j i • fderiv ℝ u y (axis j) := by
    rw [h.plane_e,frameA,colL_apply,map_sum]
    simp only [map_smul]
    rfl
  have h₃ : D.expr (h.plane P hc ht v hϑ) u y =
      ∑ i, flatA D i (∑ j, G.rootA P z j i • fderiv ℝ u y (axis j) +
        G.spinA P i z • D.S (u y)) := by
    rw [← block_axis]
    refine congrArg D.A (PiLp.ext fun i => ?_)
    exact (D.grad_apply _ u y i).trans (by rw [h₁]; exact congrArg (· + _) (h₂ i))
  have h₄ (j : Fin 2) (w : W) : G.coeffA D P j z w = ∑ i, G.rootA P z j i • flatA D i w :=
    symbol_axis D _ w
  have h₅ : G.coeffB D P z (u y) =
      ∑ i, G.spinA P i z • flatA D i (D.S (u y)) + Complex.I • u y := by
    simp only [coeffB,add_apply,_root_.sum_apply,smul_apply,flatB]
    rfl
  have h₆ (i : Fin 2) (c : ℝ) (w : W) : flatA D i (c • w) = c • flatA D i w :=
    (flatA D i).map_smul_of_tower c w
  rw [h₃,h₅]
  simp only [h₄,map_add,map_sum,h₆,Finset.sum_add_distrib]
  rw [Finset.sum_comm,add_assoc]

end Blocks

end Geometry
end Curvature.Optical.MassiveShear

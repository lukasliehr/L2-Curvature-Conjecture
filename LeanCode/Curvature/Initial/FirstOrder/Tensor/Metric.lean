import Curvature.Initial.FirstOrder.Tensor.Jet
import Curvature.Initial.Local.Spatial

/-!
# Metric jets along straight lines

For Lemma 53.14 the Cartesian connection is the Levi-Civita
connection. Differentiating the inverse identity gives the other
variance of the connection action.
-/

open Filter MeasureTheory Set Matrix
open scoped Matrix.Norms.Frobenius ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.FirstOrder.Tensor
open Parabolic.Graph (Field Label Plane Ambient)
open RicciCoordinates (Mat form field)
open Continuity (region box invRoot invRoot_sq invRoot_pos frame)
open Curvature.Tensor (Entries MatrixJet matrixJet_const)
open Sobolev (axis)

variable {m r s : ℕ} {b : ℝ} {g : Field} {f dt : Label → ℝ} {T : TField m r s}
    (h : GraphMeasures.Data b g f dt)
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

def line (x v : Ambient) (t : ℝ) := x + t • v

private theorem left (G : Mat 3) (v : Ambient) (j : Fin 3) :
    form G v (axis j) = ∑ i, v i * G i j := by
  simp [RicciCoordinates.form_apply,axis,mul_comm]

private theorem right (G : Mat 3) (v : Ambient) (i : Fin 3) :
    form G (axis i) v = ∑ j, G i j * v j := by
  simp [RicciCoordinates.form_apply,axis]

include h

theorem metric_jet (x v : Ambient) :
    let A := gamma g x v
    MatrixJet (fun t => g (line x v t)) (g x) (g x * A - (-Aᵀ) * g x) := by
  intro A
  refine ⟨by simp [line],?_⟩
  intro i j
  have hm := Continuity.Rotation.metric h.metric h.definite
  have hd := (hm.smooth.differentiableOn (by simp) _ (mem_univ x)).differentiableAt univ_mem
  have hu := Chart.hasFDerivAt_eval (Chart.hasFDerivAt_eval hd.hasFDerivAt (axis i)) (axis j)
  have he : (fun y => field g y (axis i) (axis j)) = fun y => g y i j :=
    funext fun _ => RicciCoordinates.form_axis _ i j
  have hz : HasDerivAt (fun t => g (line x v t) i j) (fderiv ℝ (field g) x v (axis i) (axis j)) 0 := by
    rw [← show (fun t => field g (line x v t) (axis i) (axis j)) =
      (fun t => g (line x v t) i j) from funext fun _ => congrFun he _]
    exact hu.hasLineDerivAt v
  rw [hm.compatible (mem_univ x),field,left,right] at hz
  simp only [A,gamma,Matrix.neg_mul,sub_neg_eq_add,Matrix.add_apply,Matrix.mul_apply,
    Matrix.transpose_apply,Matrix.of_apply]
  rwa [add_comm]

theorem inverse_jet (x v : Ambient) :
    let A := gamma g x v
    MatrixJet (fun t => (g (line x v t))⁻¹) (g x)⁻¹ ((g x)⁻¹ * (-Aᵀ) - A * (g x)⁻¹) := by
  intro A
  let G := g x
  let y (t : ℝ) := g (line x v t)
  let Z (z : Ambient) := (g z)⁻¹
  let D : Mat 3 := Matrix.of fun i j => fderiv ℝ (fun z => Z z i j) x v
  have hi : MatrixJet (fun t => (y t)⁻¹) G⁻¹ D := by
    refine ⟨by simp [y,line,G],fun i j => ?_⟩
    have hh : ContDiff ℝ ∞ (fun z => Z z i j) :=
      (RicciCoordinates.coord i j).contDiff.comp (Parabolic.Graph.inverse_smooth h.metric h.definite)
    exact ((hh.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt v)
  have hu (z : Ambient) : (g z)⁻¹ * g z = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (h.definite z).det_pos.ne')
  have hd : D * G + G⁻¹ * (G * A - (-Aᵀ) * G) = 0 :=
    ((hi.mul (metric_jet h x v)).unique (matrixJet_const (1 : Mat 3))
      (.of_forall fun _ => hu _)).2
  have hr : G * G⁻¹ = 1 := mul_eq_one_comm.mp (hu x)
  have hl : G⁻¹ * G = 1 := hu x
  have he := congrArg (fun M => M * G⁻¹) hd
  simp only [Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc,hr,
    Matrix.mul_one,Matrix.zero_mul] at he
  rw [← Matrix.mul_assoc G⁻¹ G,hl,Matrix.one_mul] at he
  have H : D = G⁻¹ * (-Aᵀ) - A * G⁻¹ := by
    exact (eq_neg_of_add_eq_zero_left he).trans (by abel)
  rw [← H]
  exact hi

end Curvature.Initial.FirstOrder.Tensor

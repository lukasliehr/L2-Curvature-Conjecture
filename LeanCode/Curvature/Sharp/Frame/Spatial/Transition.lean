import Curvature.Sharp.Frame.Spatial.Identity
import Curvature.Sharp.Frame.Connection

/-!
# The two transition derivatives

Differentiate each frame vector to obtain the change of connection
matrix. Differentiate the inverse relation to obtain the reverse
transition. Both statements concern arbitrary spatial directions.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology InnerProductSpace Real Manifold
noncomputable section

namespace Curvature.Sharp.Frame
open Sobolev (L2Class axis)
open Heat.Plane (Comparable)
open Tensor (Entries MatrixJet transition frameMatrix covar act)
variable {K : ℝ} {p q : ℕ}

local notation "I₀" => 𝓘(ℝ,X)
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℝ

namespace Spatial

def path (x v : X) (s : ℝ) : X := x + s • v

@[simp] theorem path_zero (x v : X) : path x v 0 = x := by simp [path]

theorem path_derivative (x v : X) : HasDerivAt (path x v) v 0 := by
  simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x

theorem inverse_jet {B A : ℝ → M₂} {M N D Γ Δ : M₂}
    (hB : MatrixJet B M D) (hA : MatrixJet A N (N * Δ - Γ * N))
    (h : ∀ t, B t * A t = 1) (hi : N * M = 1) :
    MatrixJet B M (M * Γ - Δ * M) := by
  have he := ((hB.mul hA).unique (Tensor.matrixJet_const 1) (Eventually.of_forall h))
  have hd : D * N = (M * Γ - Δ * M) * N := by
    rw [eq_neg_of_add_eq_zero_left he.2,Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc,
      ← Matrix.mul_assoc,he.1,Matrix.one_mul,Matrix.mul_assoc Δ M N,he.1,Matrix.mul_one]
    abel
  have hh : D = M * Γ - Δ * M := by
    have hh := congrArg (· * M) hd
    simpa only [Matrix.mul_assoc,hi,Matrix.mul_one] using hh
  rwa [← hh]

end Spatial

namespace Leaf

open Spatial
variable (L : Leaf K)

def omegaMatrix (x v : X) : M₂ := Matrix.of (L.omega x v)

theorem frame_jet (x v : X) :
    MatrixJet (fun t => transition (L.e (path x v t)) basis) (transition (L.e x) basis)
      (transition (L.e x) basis * L.omegaMatrix x v - gamma L.P x v * transition (L.e x) basis) := by
  refine ⟨by rw [path_zero],fun i j => ?_⟩
  let G := Chart.christoffel L.P.g x v
  have h₁ : (transition (L.e x) basis * L.omegaMatrix x v) i j =
      basis.dualBasis i (frameGradient L.P L.e x v j) := by
    rw [Matrix.mul_apply,← Tensor.evaluation_sum (L.e x)]
    simp only [omegaMatrix,Matrix.of_apply,L.omega_coord,Tensor.transition_apply,Basis.dualBasis_apply]
  have h₂ : (gamma L.P x v * transition (L.e x) basis) i j =
      basis.dualBasis i (G (L.e x j)) := by
    rw [Matrix.mul_apply]
    simp only [gamma,Tensor.frameMatrix_apply,Tensor.transition_apply]
    exact Tensor.evaluation_sum basis ((basis.dualBasis i).comp G.toLinearMap) (L.e x j)
  rw [Matrix.sub_apply,h₁,h₂,frameGradient,map_add,add_sub_cancel_right]
  have he := ((L.smooth j).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0
    (path_derivative x v)
  rw [path_zero] at he
  exact (basis.dualBasis i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ he

theorem coframe_jet (x v : X) :
    MatrixJet (fun t => transition basis (L.e (path x v t))) (transition basis (L.e x))
      (transition basis (L.e x) * gamma L.P x v - L.omegaMatrix x v * transition basis (L.e x)) := by
  let D : M₂ := Matrix.of fun i j => fderiv ℝ (fun y => transition basis (L.e y) i j) x v
  have hB : MatrixJet (fun t => transition basis (L.e (path x v t))) (transition basis (L.e x)) D := by
    refine ⟨by rw [path_zero],fun i j => ?_⟩
    have h := ((L.coframe_smooth i j).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0
      (path_derivative x v)
    rw [path_zero] at h
    exact h
  exact inverse_jet hB (L.frame_jet x v)
    (fun s => (Tensor.transition_inv basis (L.e (path x v s))).2)
    (Tensor.transition_inv basis (L.e x)).1

end Leaf
end Curvature.Sharp.Frame
